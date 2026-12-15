import P.NumberFieldHeightBoundCondition_M45419

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.SubfieldPolynomial_2

variable {F : Type} [Field F] {M : ℕ}

theorem aeval_smul_of_is_homogeneous {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem vanishes_on_line_iff_components [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with h_arg_8980
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, h_arg_8980,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [h_arg_8980, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def projective_vanishing_ideal (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem mem_projective_vanishing_ideal_iff {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ projective_vanishing_ideal Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [projective_vanishing_ideal, Submodule.mem_iInf, RingHom.mem_ker]

theorem mem_projective_ideal_iff {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ projective_vanishing_ideal Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [mem_projective_vanishing_ideal_iff]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [aeval_smul_of_is_homogeneous hg, h x hx, mul_zero]

theorem homogeneous_component_mem_vanishing_ideal [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ projective_vanishing_ideal Q) (d : ℕ) : homogeneousComponent d p ∈ projective_vanishing_ideal Q := by
  rw [mem_projective_ideal_iff (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (vanishes_on_line_iff_components p x.rep).1 (mem_projective_vanishing_ideal_iff.1 hp x hx) d

theorem projective_ideal_antitone {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    projective_vanishing_ideal Q ≤ projective_vanishing_ideal Q' := fun _ hp =>
  mem_projective_vanishing_ideal_iff.2 fun x hx c => mem_projective_vanishing_ideal_iff.1 hp x (h hx) c

theorem infinite_field_of_infinite_projective_set {P : Set (Projectivization F (Fin (M + 1) → F))}
    (hP : P.Infinite) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite (Projectivization F (Fin (M + 1) → F)) :=
    Finite.of_injective (fun x => x.rep) fun x y h => by
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul]; exact h.symm⟩
        _ = y := Projectivization.mk_rep y
  exact hP (Set.toFinite P)

theorem exists_infinite_stable_vanishing_ideal (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → projective_vanishing_ideal Q' = projective_vanishing_ideal Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = projective_vanishing_ideal Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra eva_108
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (projective_ideal_antitone hQ') (Ne.symm eva_108))

theorem vanishes_of_infinite_zero_set {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → projective_vanishing_ideal Q' = projective_vanishing_ideal Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ projective_vanishing_ideal {x ∈ Q | aeval x.rep g = 0} :=
    (mem_projective_ideal_iff hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (mem_projective_ideal_iff hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem projective_ideal_prime_of_stability [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → projective_vanishing_ideal Q' = projective_vanishing_ideal Q) :
    (projective_vanishing_ideal Q).IsPrime := by
  have hhom : (projective_vanishing_ideal Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact homogeneous_component_mem_vanishing_ideal hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ projective_vanishing_ideal Q := htop ▸ Submodule.mem_top
    simpa using (mem_projective_ideal_iff (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have wed_100 := (mem_projective_ideal_iff (ha.mul hb)).1 hab
    rw [mem_projective_ideal_iff ha, mem_projective_ideal_iff hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (vanishes_of_infinite_zero_set hmax ha hA)
    · refine Or.inr (vanishes_of_infinite_zero_set hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := wed_100 x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def exists_homogeneous_substitution (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem homogeneous_substitution_is_homogeneous (q : Polynomial F) (i b : Fin (M + 1)) :
    (exists_homogeneous_substitution q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem aeval_homogeneous_substitution_1 {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (exists_homogeneous_substitution q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [exists_homogeneous_substitution, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem aeval_eq_quotient_map (V : HomogeneousPrimeIdeal F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.exists_geometric_bound_of_generators p = algebraMap _ V.bombieri_lang_data (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.exists_geometric_bound_of_generators : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.bombieri_lang_data) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.bombieri_lang_data).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [HomogeneousPrimeIdeal.exists_geometric_bound_of_generators]
  rw [this]
  rfl

theorem mem_ideal_iff_aeval_eq_zero (V : HomogeneousPrimeIdeal F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.exists_geometric_bound_of_generators p = 0 := by
  rw [aeval_eq_quotient_map, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev projective_prime_of_nonvanishing_coordinate (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (projective_vanishing_ideal Q).IsPrime)
    (hh : ∀ p ∈ projective_vanishing_ideal Q, ∀ d, homogeneousComponent d p ∈ projective_vanishing_ideal Q) (b : Fin (M + 1))
    (hb : X b ∉ projective_vanishing_ideal Q) : HomogeneousPrimeIdeal F where
  M := M
  ideal := projective_vanishing_ideal Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem coordinate_field_fg (V : HomogeneousPrimeIdeal F) : V.coordinate_field_of_two_families.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j}.Finite :=
    (Set.finite_range fun weighted_polynomial_degree : Fin (V.M + 1) × Fin (V.M + 1) => V.exists_geometric_bound_of_generators weighted_polynomial_degree.1 / V.exists_geometric_bound_of_generators weighted_polynomial_degree.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem exists_transcendence_degree_bound (V : HomogeneousPrimeIdeal F) : ∃ n, HasTrdeg_1 F V.coordinate_field_of_two_families n ∧
    (n = 0 → Algebra.IsAlgebraic F V.coordinate_field_of_two_families) := by
  have : Algebra.EssFiniteType F V.coordinate_field_of_two_families :=
    IntermediateField.essFiniteType_iff.2 (coordinate_field_fg V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.coordinate_field_of_two_families
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem projective_chart_finite_exception {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (projective_vanishing_ideal Q).IsPrime) (hh : ∀ p ∈ projective_vanishing_ideal Q, ∀ d, homogeneousComponent d p ∈ projective_vanishing_ideal Q)
    (b : Fin (M + 1)) (hb : X b ∉ projective_vanishing_ideal Q) (h_loc_20254 : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (projective_prime_of_nonvanishing_coordinate Q hp hh b hb).coordinate_field_of_two_families) : Q.Finite := by
  classical
  have hcb : (projective_prime_of_nonvanishing_coordinate Q hp hh b hb).exists_geometric_bound_of_generators b ≠ 0 := by
    simpa using (mem_ideal_iff_aeval_eq_zero (projective_prime_of_nonvanishing_coordinate Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (projective_prime_of_nonvanishing_coordinate Q hp hh b hb).coordinate_field_of_two_families := fun i =>
    ⟨(projective_prime_of_nonvanishing_coordinate Q hp hh b hb).exists_geometric_bound_of_generators i / (projective_prime_of_nonvanishing_coordinate Q hp hh b hb).exists_geometric_bound_of_generators b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q tan_101 hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, exists_homogeneous_substitution (q i) i b ∈ projective_vanishing_ideal Q := by
    intro i
    have h := congrArg (IntermediateField.val (projective_prime_of_nonvanishing_coordinate Q hp hh b hb).coordinate_field_of_two_families) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (mem_ideal_iff_aeval_eq_zero (projective_prime_of_nonvanishing_coordinate Q hp hh b hb) (exists_homogeneous_substitution (q i) i b)).2 ?_
    rw [aeval_homogeneous_substitution_1 _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have scaled_root_bound : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (mem_projective_ideal_iff (homogeneous_substitution_is_homogeneous _ _ _)).1 (hG i) x hx
    rw [aeval_homogeneous_substitution_1 _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (tan_101 i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact scaled_root_bound x hx hxb i
    · rintro x ⟨_, hxb⟩ y ⟨_, hyb⟩ hxy
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero := by
          refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            ⟨x.rep b / y.rep b, funext fun i => ?_⟩
          have h := congrFun hxy i
          simp only at h
          rw [div_eq_div_iff hxb hyb] at h
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hyb]
          linear_combination -h
        _ = y := Projectivization.mk_rep y
  refine (h_loc_20254.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end w_arith.Hyperbolic_1.SubfieldPolynomial_2

namespace w_arith.Hyperbolic_1

open SubfieldPolynomial_2

theorem bombieri_lang_condition_holds : bombieri_lang_condition := by
  intro F _ M P hP
  have := infinite_field_of_infinite_projective_set hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := exists_infinite_stable_vanishing_ideal P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have h_le_6741 : X b ∉ projective_vanishing_ideal Q := fun h => hb (by
    simpa using (mem_projective_ideal_iff (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := projective_ideal_prime_of_stability hQ hmax
  have hh : ∀ p ∈ projective_vanishing_ideal Q, ∀ d, homogeneousComponent d p ∈ projective_vanishing_ideal Q :=
    fun _ hp d => homogeneous_component_mem_vanishing_ideal hp d
  have h_loc_20254 : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine h_le_6741 ((mem_projective_ideal_iff (isHomogeneous_X F b)).2 ?_)
    exact vanishes_of_infinite_zero_set hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, trace_bound_of_entry_bounds, h0⟩ := exists_transcendence_degree_bound (projective_prime_of_nonvanishing_coordinate Q hp hh b h_le_6741)
  refine ⟨projective_prime_of_nonvanishing_coordinate Q hp hh b h_le_6741, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (projective_chart_finite_exception hp hh b h_le_6741 h_loc_20254 (h0 hn)), trace_bound_of_entry_bounds, hQP,
    fun g e hg => ⟨?_, vanishes_of_infinite_zero_set hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ projective_vanishing_ideal Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (mem_projective_ideal_iff hg).symm

end w_arith.Hyperbolic_1
