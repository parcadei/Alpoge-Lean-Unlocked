module
public import P.ExistsPointEvaluation_M41659
public import P.ExistsLiftOfKerLe_M90545
public import P.PolynomialGrowthOnLine_M10811
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem evaluate_eisenstein_pair {ι : Type*} (F : ι → polynomial_index_space_1 g) (Q : MvPolynomial ι ℂ) (x : complex_coordinate_domain g) :
    (MvPolynomial.aeval F Q).1 x = MvPolynomial.eval (fun i => (F i).1 x) Q := by
  change holomorphic_subalgebra.value_1 x (MvPolynomial.aeval F Q) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

private theorem homogeneous_substitution_degree {ι : Type*} [Fintype ι] {k d : ℕ} {F : ι → polynomial_index_space_1 g}
    (hF : ∀ i, period_degree_condition k (F i)) {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous d) :
    period_degree_condition (k * d) (MvPolynomial.aeval F Q) := by
  choose f hf using hF
  refine ⟨fun τ => MvPolynomial.eval (fun i => f i τ) Q, fun x => ?_⟩
  rw [evaluate_eisenstein_pair]
  change _ = _ * MvPolynomial.eval (fun i => f i (matrix_of_coordinates x.1)) Q
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, m i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.mp hm)
  simp_rw [hf, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private theorem aeval_homogeneous_component_eq_zero_1 {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    {F : ι → polynomial_index_space_1 g} (hF : ∀ i, period_degree_condition k (F i)) {Q : MvPolynomial ι ℂ}
    (hQ : MvPolynomial.aeval F Q = 0) (d : ℕ) :
    MvPolynomial.aeval F (MvPolynomial.homogeneousComponent d Q) = 0 := by
  classical
  set G : ℕ → polynomial_index_space_1 g := fun e =>
    if k ∣ e then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent (e / k) Q) else 0 with h_loc_7129
  have hG : ∀ e, period_degree_condition e (G e) := by
    intro e
    by_cases he : k ∣ e
    · simp only [h_loc_7129, he, ↓reduceIte]
      have := homogeneous_substitution_degree hF (MvPolynomial.homogeneousComponent_isHomogeneous (e / k) Q)
      rwa [Nat.mul_div_cancel' he] at this
    · simp only [h_loc_7129, he, ↓reduceIte]
      exact period_degree_zero e
  have hsum : ∀ N, ∑ e ∈ Finset.range (k * N), G e =
      ∑ d ∈ Finset.range N, MvPolynomial.aeval F (MvPolynomial.homogeneousComponent d Q) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp [h_loc_7129, Nat.mul_div_cancel_left _ hk]
      · intro j hj hj0
        have : ¬ k ∣ k * N + j := by
          rw [Nat.dvd_add_right (dvd_mul_right k N)]
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj)
        simp [h_loc_7129, this]
      · intro h
        exact absurd (Finset.mem_range.2 hk) h
  have h0 : ∑ e ∈ Finset.range (k * (Q.totalDegree + 1)), G e = 0 := by
    rw [hsum, ← map_sum, MvPolynomial.sum_homogeneousComponent, hQ]
  by_cases hd : d < Q.totalDegree + 1
  · have := homogeneous_components_eq_zero hG h0 (k * d) (Nat.mul_lt_mul_of_pos_left hd hk)
    simpa [h_loc_7129, Nat.mul_div_cancel_left _ hk] using this
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega), map_zero]

private theorem not_mem_vars_of_uniform_bound {N : Type*} [DecidableEq N] {p δ : MvPolynomial N ℂ} (hδ : δ ≠ 0)
    (i : N) (b : (N → ℂ) → ℝ) (hb : ∀ w t, b (Function.update w i t) = b w)
    (hp : ∀ w, MvPolynomial.eval w δ ≠ 0 → ‖MvPolynomial.eval w p‖ ≤ b w) : i ∉ p.vars := by
  classical
  intro hi
  set e := Equiv.optionSubtypeNe i with he
  let σ := {j // j ≠ i}
  let opt : MvPolynomial N ℂ → Polynomial (MvPolynomial σ ℂ) := fun q =>
    MvPolynomial.optionEquivLeft ℂ σ (MvPolynomial.rename e.symm q)
  have h_loc_20420 : Function.Injective opt := (MvPolynomial.optionEquivLeft ℂ σ).injective.comp
    (MvPolynomial.rename_injective _ e.symm.injective)
  have heval : ∀ (q : MvPolynomial N ℂ) (s : σ → ℂ) (t : ℂ),
      MvPolynomial.eval (fun j => Option.elim (e.symm j) t s) q =
        Polynomial.eval t (Polynomial.map (MvPolynomial.eval s) (opt q)) := by
    intro q s t
    rw [← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename]
    rfl
  have h_loc_12675 : ∀ (s : σ → ℂ) (t : ℂ), (fun j => Option.elim (e.symm j) t s) =
      Function.update (fun j => Option.elim (e.symm j) 0 s) i t := by
    intro s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp [he]
    · rw [Function.update_of_ne hj, he, Equiv.optionSubtypeNe_symm_of_ne hj]
      rfl
  obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
  have hcoeff : (opt p).coeff (m i) ≠ 0 := by
    intro h0
    have := MvPolynomial.optionEquivLeft_coeff_some_coeff_none (R := ℂ) (S₁ := σ)
      (Finsupp.mapDomain e.symm m) (MvPolynomial.rename e.symm p)
    rw [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] at this
    have hnone : (Finsupp.mapDomain e.symm m) none = m i := by
      rw [← Equiv.optionSubtypeNe_symm_self i, ← he, Finsupp.mapDomain_apply_of_injective e.symm.injective]
    rw [hnone] at this
    change ((opt p).coeff (m i)).coeff _ = _ at this
    rw [h0] at this
    exact (MvPolynomial.mem_support_iff.1 hm) (by simpa using this.symm)
  have exists_weighted_homogeneous_monic_relation : 0 < (opt p).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hmi))
      (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hp0 : opt p ≠ 0 := fun h => by simp [h] at exists_weighted_homogeneous_monic_relation
  have h_loc_14791 : opt 0 = 0 := by simp [opt]
  have prime_bound_le : opt δ ≠ 0 := fun h => hδ (h_loc_20420 (h.trans h_loc_14791.symm))
  obtain ⟨s, hs⟩ : ∃ s : σ → ℂ,
      MvPolynomial.eval s ((opt p).leadingCoeff * (opt δ).leadingCoeff) ≠ 0 := by
    by_contra! h
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hp0) (Polynomial.leadingCoeff_ne_zero.2 prime_bound_le) ?_
    exact MvPolynomial.funext fun x => by simpa using h x
  rw [map_mul] at hs
  set q := Polynomial.map (MvPolynomial.eval s) (opt p)
  set d := Polynomial.map (MvPolynomial.eval s) (opt δ)
  have hq : 0 < q.degree := by
    rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul hs)]
    exact exists_weighted_homogeneous_monic_relation
  have hd : d ≠ 0 := by
    intro h
    have := Polynomial.degree_map_eq_of_leadingCoeff_ne_zero (MvPolynomial.eval s) (right_ne_zero_of_mul hs)
    rw [show Polynomial.map (MvPolynomial.eval s) (opt δ) = d from rfl, h, Polynomial.degree_zero, eq_comm,
      Polynomial.degree_eq_bot] at this
    exact prime_bound_le this
  have hz : Filter.Tendsto (fun x : ℝ => ‖(x : ℂ)‖) Filter.atTop Filter.atTop := by
    exact Filter.Tendsto.congr (fun x => (Complex.norm_real x).symm) tendsto_norm_atTop_atTop
  have h1 := (q.tendsto_norm_atTop hq hz).eventually_gt_atTop (b fun j => Option.elim (e.symm j) 0 s)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, d.eval (x : ℂ) ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop (∑ z ∈ d.roots.toFinset, ‖z‖)] with x hx scaled_root_bound
    have hmem : (x : ℂ) ∈ d.roots.toFinset := by simp [Polynomial.mem_roots hd, scaled_root_bound]
    have hle := Finset.single_le_sum (fun z _ => norm_nonneg z) hmem
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    linarith [le_abs_self x]
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  have hw := hp _ (by rw [heval]; exact hx2)
  rw [heval, h_loc_12675 s x, hb] at hw
  linarith

private theorem extend_algebraically_independent_family {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {r : ℕ} {v : Fin r → A} (wed_100 : AlgebraicIndependent ℂ v) :
    ∃ (n : ℕ) (z : Fin n → A) (emb : Fin r → Fin n), Function.Injective emb ∧ z ∘ emb = v ∧
      AlgebraicIndependent ℂ z ∧ Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A := by
  obtain ⟨t, hvt, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) (s := Set.range v) wed_100.to_subtype_range
  have : Finite t := by
    have h1 := ht.lift_cardinalMk_eq_trdeg
    have h2 := trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := A)
    rw [Cardinal.lift_id, Cardinal.lift_id] at h1
    rw [← h1] at h2
    exact Cardinal.mk_lt_aleph0_iff.1 h2
  let e := (Finite.equivFin t).symm
  refine ⟨Nat.card t, fun i => (e i : A), fun j => e.symm ⟨v j, hvt (Set.mem_range_self j)⟩,
    fun j j' h_loc_15441 => wed_100.injective (congrArg Subtype.val (e.symm.injective h_loc_15441)), ?_,
    ht.1.comp e e.injective, ?_⟩
  · funext j
    change ((e (e.symm _) : t) : A) = v j
    rw [Equiv.apply_symm_apply]
  · have hrange : Set.range (fun i => (e i : A)) = Set.range ((↑) : t → A) :=
      e.surjective.range_comp _
    rw [hrange]
    exact ht.isAlgebraic

private theorem differentiable_mv_polynomial_eval {N : Type*} [Fintype N] (p : MvPolynomial N ℂ) :
    Differentiable ℂ fun w : N → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

private theorem exists_eval₂_eq_zero {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ}
    {z : Fin n → A} (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) (a : A) :
    ∃ q : Polynomial (MvPolynomial (Fin n) ℂ), q ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom a q = 0 := by
  obtain ⟨q, tan_101, hq⟩ := halg.isAlgebraic a
  refine ⟨q.map hz.aevalEquiv.symm.toRingEquiv.toRingHom,
    (Polynomial.map_ne_zero_iff hz.aevalEquiv.symm.injective).2 tan_101, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (MvPolynomial.aeval z).toRingHom.comp hz.aevalEquiv.symm.toRingEquiv.toRingHom =
      algebraMap (↥(Algebra.adjoin ℂ (Set.range z))) A := by
    ext y
    change MvPolynomial.aeval z (hz.aevalEquiv.symm y) = _
    rw [← hz.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  rw [hcomp, ← Polynomial.aeval_def, hq]

private theorem exists_polynomial_relation_over_generators_1 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ}
    {z : Fin n → A} (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) (a : A) :
    ∃ μ : Polynomial (MvPolynomial (Fin n) ℂ), Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom a μ = 0 ∧
      Irreducible (μ.map (algebraMap (MvPolynomial (Fin n) ℂ) (FractionRing (MvPolynomial (Fin n) ℂ)))) := by
  classical
  obtain ⟨q, tan_101, hq⟩ := exists_eval₂_eq_zero hz halg a
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod tan_101
  set ev := Polynomial.eval₂RingHom (MvPolynomial.aeval (R := ℂ) z).toRingHom a
  have height_bound_prod : ev (UniqueFactorizationMonoid.factors q).prod = 0 := by
    have : ev ((UniqueFactorizationMonoid.factors q).prod * u) = 0 := by
      rw [hu]
      exact hq
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (ev.isUnit_map u.isUnit).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at height_bound_prod
  obtain ⟨μ, hμ, hμ0⟩ := height_bound_prod
  have hirr := UniqueFactorizationMonoid.irreducible_of_factor μ hμ
  refine ⟨μ, hμ0, ?_⟩
  have exists_weighted_homogeneous_monic_relation : μ.natDegree ≠ 0 := by
    intro h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h
    have hc : MvPolynomial.aeval z (μ.coeff 0) = 0 := by
      have := hμ0
      rw [hC] at this
      simpa [ev] using this
    have hc0 : μ.coeff 0 = 0 := (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ℂ) z)).1 hz _ hc
    exact hirr.ne_zero (by rw [hC, hc0, map_zero])
  exact (hirr.isPrimitive exists_weighted_homogeneous_monic_relation).irreducible_iff_irreducible_map_fraction_map.1 hirr

private theorem exists_relation_with_nonzero_constant_1 {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ}
    {z : Fin n → A} (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) {a : A} (ha : a ≠ 0) :
    ∃ ρ : Polynomial (MvPolynomial (Fin n) ℂ), ρ.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom a ρ = 0 := by
  obtain ⟨q, tan_101, hq⟩ := exists_eval₂_eq_zero hz halg a
  obtain ⟨ρ, hρ, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q tan_101 0
  refine ⟨ρ, by simpa [Polynomial.X_dvd_iff] using hdvd, ?_⟩
  rw [hρ, Polynomial.eval₂_mul] at hq
  exact (mul_eq_zero.1 hq).resolve_left (by simp [ha])

private theorem algebraic_dependence_of_polynomial_growth {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {r : ℕ} {v : Fin r → A} (wed_100 : AlgebraicIndependent ℂ v) {δ P : A} (hδ : δ ≠ 0)
    {B : ℝ} {K : ℕ} (hb : ∀ φ : A →ₐ[ℂ] ℂ, φ δ ≠ 0 → ‖φ P‖ ≤ B * (1 + ‖fun j => φ (v j)‖) ^ K) :
    ∃ (m : ℕ) (c : ℕ → MvPolynomial (Fin r) ℂ),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval v (c j) * P ^ j = 0 := by
  classical
  obtain ⟨n, z, emb, h_loc_6245, bounded_specialize_integer_variables, hz, halg⟩ := extend_algebraically_independent_family wed_100
  obtain ⟨μ, hμ, hirr⟩ := exists_polynomial_relation_over_generators_1 hz halg P
  obtain ⟨ρ, h_lt_505, hρ⟩ := exists_relation_with_nonzero_constant_1 hz halg hδ
  obtain ⟨h, log_height_linear_family, hlift⟩ := specialize_polynomial_relation z hz halg P μ hμ hirr
  have hμ0 : μ ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, Polynomial.map_zero])
  set a := μ.leadingCoeff with ha
  set m := μ.natDegree with hm
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hμ0
  set D := h * ρ.coeff 0 * a with hD
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero log_height_linear_family h_lt_505) ha0
  have h_loc_21159 : ∀ w : Fin n → ℂ, MvPolynomial.eval w D ≠ 0 → MvPolynomial.eval w a ≠ 0 := fun w hw =>
    right_ne_zero_of_mul (by rwa [hD, map_mul] at hw)
  have scaled_root_bound : ∀ w : Fin n → ℂ, MvPolynomial.eval w D ≠ 0 → ∀ p₀ : ℂ,
      (μ.map (MvPolynomial.eval w)).eval p₀ = 0 → ‖p₀‖ ≤ B * (1 + ‖w ∘ emb‖) ^ K := by
    intro w hw p₀ hp₀
    rw [hD, map_mul, map_mul] at hw
    obtain ⟨φ, h_loc_21117, h_loc_16527⟩ := hlift w (left_ne_zero_of_mul (left_ne_zero_of_mul hw)) p₀ hp₀
    have hφc : ∀ c, φ (MvPolynomial.aeval z c) = MvPolynomial.eval w c := by
      intro c
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def, Algebra.algebraMap_self]
      have : (fun i => φ (z i)) = w := funext h_loc_21117
      rw [this]
      rfl
    have h_ne_zero_1024 : φ δ ≠ 0 := by
      intro h0
      apply right_ne_zero_of_mul (left_ne_zero_of_mul hw)
      have := congrArg φ hρ
      rw [map_zero, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, AlgHom.coe_toRingHom, h0,
        Polynomial.eval₂_at_zero] at this
      rw [← hφc]
      exact this
    have h_loc_2569 : (fun j => φ (v j)) = w ∘ emb := by
      funext j
      rw [← bounded_specialize_integer_variables]
      exact h_loc_21117 (emb j)
    rw [← h_loc_16527, ← h_loc_2569]
    exact hb φ h_ne_zero_1024
  set B₁ := max B 1 with hB₁
  have hcoeff : ∀ j, ∀ w : Fin n → ℂ, MvPolynomial.eval w D ≠ 0 →
      ‖MvPolynomial.eval w (μ.coeff j) / MvPolynomial.eval w a‖ ≤
        B₁ ^ m * m.choose j * (1 + ‖w ∘ emb‖) ^ (K * m) := by
    intro j w hw
    have hwa := h_loc_21159 w hw
    set q := Polynomial.C (MvPolynomial.eval w a)⁻¹ * μ.map (MvPolynomial.eval w) with hq
    have hlead : (μ.map (MvPolynomial.eval w)).leadingCoeff = MvPolynomial.eval w a :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hwa
    have h_loc_14663 : q.natDegree = m := by
      rw [hq, Polynomial.natDegree_C_mul (inv_ne_zero hwa),
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hwa]
    have hqm : q.Monic := by
      rw [Polynomial.Monic, hq, Polynomial.leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (inv_ne_zero hwa)),
        hlead, inv_mul_cancel₀ hwa]
    have hX : 1 ≤ 1 + ‖w ∘ emb‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h3 : ∀ p₀ ∈ (q.map (RingHom.id ℂ)).roots, ‖p₀‖ ≤ B₁ * (1 + ‖w ∘ emb‖) ^ K := by
      intro p₀ hp₀
      rw [Polynomial.map_id, hq, Polynomial.roots_C_mul _ (inv_ne_zero hwa)] at hp₀
      have eva_108 : μ.map (MvPolynomial.eval w) ≠ 0 := by
        intro h0
        rw [h0, Polynomial.leadingCoeff_zero] at hlead
        exact hwa hlead.symm
      have := scaled_root_bound w hw p₀ ((Polynomial.mem_roots eva_108).1 hp₀)
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _))
    have hsplit := IsAlgClosed.splits (q.map (RingHom.id ℂ))
    have := Polynomial.coeff_le_of_roots_le j hqm hsplit h3
    rw [Polynomial.map_id, h_loc_14663, hq, Polynomial.coeff_C_mul, Polynomial.coeff_map] at this
    rw [div_eq_inv_mul]
    refine this.trans ?_
    have hB1 : 1 ≤ B₁ := le_max_right _ _
    calc (B₁ * (1 + ‖w ∘ emb‖) ^ K) ^ (m - j) * (m.choose j : ℝ)
        ≤ (B₁ * (1 + ‖w ∘ emb‖) ^ K) ^ m * (m.choose j : ℝ) := by
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hX)
          · omega
      _ = B₁ ^ m * m.choose j * (1 + ‖w ∘ emb‖) ^ (K * m) := by
          rw [mul_pow, ← pow_mul]
          ring
  have exists_mvpolynomial_of_bivariate : ∀ j, ∃ c : MvPolynomial (Fin r) ℂ, a * MvPolynomial.rename emb c = μ.coeff j := by
    intro j
    have hdiff : DifferentiableOn ℂ (fun w => MvPolynomial.eval w (μ.coeff j) / MvPolynomial.eval w a)
        {w | MvPolynomial.eval w D ≠ 0} := by
      simp_rw [div_eq_mul_inv]
      exact fun w hw => ((differentiable_mv_polynomial_eval (μ.coeff j) w).mul
        ((differentiable_mv_polynomial_eval a w).inv (h_loc_21159 w hw))).differentiableWithinAt
    have h_loc_7711 : ∀ w : Fin n → ℂ, ‖w ∘ emb‖ ≤ ‖w‖ := fun w =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => norm_le_pi_norm w (emb i)
    obtain ⟨p, hp⟩ := polynomial_extension_of_growth hD0 hdiff (C := B₁ ^ m * m.choose j) (K := K * m)
      fun w hw => (hcoeff j w hw).trans (by gcongr; exact h_loc_7711 w)
    have hpa : a * p = μ.coeff j := by
      have : (a * p - μ.coeff j) * D = 0 := by
        refine MvPolynomial.funext fun w => ?_
        rw [map_mul, map_zero]
        by_cases hw : MvPolynomial.eval w D = 0
        · rw [hw, mul_zero]
        · rw [map_sub, map_mul, ← hp w hw, mul_div_cancel₀ _ (h_loc_21159 w hw), sub_self, zero_mul]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hD0)
    have h_mem_558 : ↑p.vars ⊆ Set.range emb := by
      intro i hi
      by_contra eva_108
      refine not_mem_vars_of_uniform_bound hD0 i (fun w => B₁ ^ m * m.choose j * (1 + ‖w ∘ emb‖) ^ (K * m))
        (fun w t => ?_) (fun w hw => ?_) hi
      · have : Function.update w i t ∘ emb = w ∘ emb := by
          funext l
          exact Function.update_of_ne (fun h' => eva_108 ⟨l, h'⟩) t w
        rw [this]
      · rw [← hp w hw]
        exact hcoeff j w hw
    obtain ⟨c, hc⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p emb h_loc_6245 h_mem_558
    exact ⟨c, by rw [hc, hpa]⟩
  choose c hc using exists_mvpolynomial_of_bivariate
  refine ⟨m, c, ?_⟩
  have hza : MvPolynomial.aeval z a ≠ 0 := fun h0 =>
    ha0 ((injective_iff_map_eq_zero (MvPolynomial.aeval (R := ℂ) z)).1 hz _ h0)
  refine (mul_eq_zero.1 ?_).resolve_left hza
  have heq := hμ
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at heq
  rw [mul_add, Finset.mul_sum, ← heq, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    change _ = MvPolynomial.aeval z (μ.coeff j) * P ^ j
    rw [← hc j, map_mul, MvPolynomial.aeval_rename, bounded_specialize_integer_variables, mul_assoc]

private theorem algebra_hom_aeval {A σ : Type*} [CommRing A] [Algebra ℂ A] (φ : A →ₐ[ℂ] ℂ) (x : σ → A)
    (Q : MvPolynomial σ ℂ) : φ (MvPolynomial.aeval x Q) = MvPolynomial.eval (fun i => φ (x i)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

private theorem homogeneous_relations_of_graded_kernel {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {ι : Type} [Fintype ι] (F : ι → A)
    (hrel : ∀ Q : MvPolynomial ι ℂ, MvPolynomial.aeval F Q = 0 →
      ∀ d, MvPolynomial.aeval F (MvPolynomial.homogeneousComponent d Q) = 0)
    {δ P : A} (hδ : δ ≠ 0) {C : ℝ} {T : ℕ}
    (hb : ∀ φ : A →ₐ[ℂ] ℂ, φ δ ≠ 0 → ‖φ P‖ ≤ C * ‖fun i => φ (F i)‖ ^ T) :
    ∃ (m : ℕ) (a : ℕ → A), (∀ j, a j ∈ Algebra.adjoin ℂ (Set.range F)) ∧
      P ^ m + ∑ j ∈ Finset.range m, a j * P ^ j = 0 := by
  classical
  obtain ⟨r, l, hind, hint⟩ := homogeneous_kernel_of_component_vanishing F hrel
  set v : Fin r → A := fun i => ∑ j, (l i j : ℂ) • F j with wed_100
  have h_ne_zero_193 : ∀ j, ∃ RationalAndLocalMatrixData : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, ‖φ (F j)‖ ≤ RationalAndLocalMatrixData * ‖fun i => φ (v i)‖ := by
    intro j
    obtain ⟨exists_uniform_theta_exponent, Q, -, hQ, heq⟩ := hint j
    obtain ⟨RationalAndLocalMatrixData, h_mem_803⟩ := norm_root_le_mul_norm exists_uniform_theta_exponent Q hQ
    refine ⟨RationalAndLocalMatrixData, fun φ => h_mem_803 _ _ ?_⟩
    have := congrArg φ heq
    simp only [map_add, map_pow, map_sum, map_mul, map_zero, algebra_hom_aeval] at this
    exact this
  choose ChainMatrixConditions hCf using h_ne_zero_193
  set C₁ := ∑ j, |ChainMatrixConditions j| with hC₁
  have h_le_1863 : 0 ≤ C₁ := Finset.sum_nonneg fun j _ => abs_nonneg (ChainMatrixConditions j)
  obtain ⟨m, c, hc⟩ := algebraic_dependence_of_polynomial_growth hind (P := P) hδ (B := |C| * C₁ ^ T) (K := T) (by
    intro φ hφ
    have hnorm : ‖fun i => φ (F i)‖ ≤ C₁ * ‖fun i => φ (v i)‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      refine (hCf i φ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (ChainMatrixConditions j)) (Finset.mem_univ i))
    calc ‖φ P‖ ≤ C * ‖fun i => φ (F i)‖ ^ T := hb φ hφ
      _ ≤ |C| * ‖fun i => φ (F i)‖ ^ T := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (C₁ * ‖fun i => φ (v i)‖) ^ T := by gcongr
      _ ≤ |C| * C₁ ^ T * (1 + ‖fun i => φ (v i)‖) ^ T := by
        rw [mul_pow, mul_assoc]
        gcongr
        linarith [norm_nonneg fun i => φ (v i)])
  refine ⟨m, fun j => MvPolynomial.aeval v (c j), fun j => ?_, hc⟩
  have h_mem_1658 : ∀ i, v i ∈ Algebra.adjoin ℂ (Set.range F) := fun i =>
    Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _
  have : MvPolynomial.aeval v (c j) ∈ Algebra.adjoin ℂ (Set.range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c j, rfl⟩
  exact Algebra.adjoin_le (Set.range_subset_iff.2 h_mem_1658) this

private theorem is_integral_of_monic_power_relation {B : Type*} [CommRing B] [Algebra ℂ B] {S : Subalgebra ℂ B}
    {P : B} {m : ℕ} {a : ℕ → B} (ha : ∀ j, a j ∈ S) (hP : P ^ m + ∑ j ∈ Finset.range m, a j * P ^ j = 0) :
    IsIntegral S P := by
  classical
  set b : ℕ → S := fun j => ⟨a j, ha j⟩
  have exists_weighted_homogeneous_monic_relation : (∑ j ∈ Finset.range m, (Polynomial.C (b j) : Polynomial S) * Polynomial.X ^ j).degree <
      (m : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun j hj =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
  refine ⟨_, Polynomial.monic_X_pow_add exists_weighted_homogeneous_monic_relation, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, b] using hP

theorem bounded_period_elimination {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → polynomial_index_space_1 g) (P : polynomial_index_space_1 g),
      (∀ i, F i ∈ bounded_period_subalgebra g M ∧ period_degree_condition k (F i)) → 0 < k → P ∈ bounded_period_subalgebra g M →
      period_degree_condition (k * T) P → (∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
      IsIntegral (Algebra.adjoin ℂ (Set.range F)) P := by
  intro ι _ k T F P hF hk hP _ hbound
  have := finite_type_period_subalgebra hL
  obtain ⟨δ, prime_bound_le, hδ⟩ := exists_point_evaluation hL
  obtain ⟨C, hC⟩ := hbound
  let F' : ι → bounded_period_subalgebra g M := fun i => ⟨F i, (hF i).1⟩
  have com_102 : ∀ Q : MvPolynomial ι ℂ,
      ((MvPolynomial.aeval F' Q : bounded_period_subalgebra g M) : polynomial_index_space_1 g) = MvPolynomial.aeval F Q := by
    intro Q
    change (bounded_period_subalgebra g M).val (MvPolynomial.aeval F' Q) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hrel : ∀ Q : MvPolynomial ι ℂ, MvPolynomial.aeval F' Q = 0 →
      ∀ d, MvPolynomial.aeval F' (MvPolynomial.homogeneousComponent d Q) = 0 := by
    intro Q hQ d
    refine Subtype.ext ?_
    rw [com_102]
    refine aeval_homogeneous_component_eq_zero_1 hk (fun i => (hF i).2) ?_ d
    have := congrArg Subtype.val hQ
    rwa [com_102] at this
  obtain ⟨m, a, ha, h_monic_17⟩ := homogeneous_relations_of_graded_kernel F' hrel (P := ⟨P, hP⟩) prime_bound_le (C := C) (T := T)
    fun φ hφ => by
      obtain ⟨x, -, hx⟩ := hδ φ hφ
      simp only [hx]
      exact hC x
  refine is_integral_of_monic_power_relation (a := fun j => (a j : polynomial_index_space_1 g)) (fun j => ?_)
    (by simpa using congrArg Subtype.val h_monic_17)
  have : (a j : polynomial_index_space_1 g) ∈ (Algebra.adjoin ℂ (Set.range F')).map (bounded_period_subalgebra g M).val :=
    Subalgebra.mem_map.2 ⟨a j, ha j, rfl⟩
  rwa [AlgHom.map_adjoin, ← Set.range_comp] at this

theorem period_degree_of_mem_subalgebra (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → polynomial_index_space_1 g) (P : polynomial_index_space_1 g),
      (∀ i, F i ∈ bounded_period_subalgebra g M ∧ period_degree_condition k (F i)) → 0 < k → P ∈ bounded_period_subalgebra g M →
      period_degree_condition (k * T) P → (∃ C : ℝ, ∀ x : complex_coordinate_domain g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
      IsIntegral (Algebra.adjoin ℂ (Set.range F)) P := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => bounded_period_elimination (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
