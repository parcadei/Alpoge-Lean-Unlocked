module
public import P.DerivationBidegree_M22103

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private lemma bidegree_weight_eq_pair {g M : ℕ} (d : Der_100 g M ⊕ Der_100 g M →₀ ℕ) :
    Finsupp.weight (derivation_bidegree g M) d = (∑ c, d (Sum.inl c), ∑ c, d (Sum.inr c)) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_sum_type]
  ext <;> simp [derivation_bidegree, Prod.fst_sum, Prod.snd_sum]

private lemma aeval_bihomogeneous_smul_1 {g M : ℕ}
    {P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ} {j l : ℕ}
    (hP : P.IsWeightedHomogeneous (derivation_bidegree g M) (j, l)) (s r : ℂ)
    (a b : Der_100 g M → ℂ) :
    aeval (Sum.elim (s • a) (r • b)) P = s ^ j * r ^ l * aeval (Sum.elim a b) P := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  rw [bidegree_weight_eq_pair, Prod.mk.injEq] at hw
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw.1, hw.2]
  ring

private abbrev period_polynomial_eval_domain (g : ℕ) : Type :=
  (ℂ × ℂ) × ({τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ))

private def period_polynomial_eval (g M : ℕ) :
    MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ →ₗ[ℂ] (period_polynomial_eval_domain g → ℂ) :=
  LinearMap.pi fun p => (aeval (Sum.elim (p.1.1 • period_coordinate_value M p.2.1.1)
    (p.1.2 • fun c => the_102 M p.2.1.1 p.2.2 c))).toLinearMap

private lemma aeval_scaled_theta_coordinates {g M : ℕ}
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (p : period_polynomial_eval_domain g) :
    period_polynomial_eval g M P p = aeval (Sum.elim (p.1.1 • period_coordinate_value M p.2.1.1)
      (p.1.2 • fun c => the_102 M p.2.1.1 p.2.2 c)) P :=
  rfl

private def siegel_function_pullback (g j l : ℕ) :
    ({τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ) → ℂ) →ₗ[ℂ] (period_polynomial_eval_domain g → ℂ) where
  toFun f p := p.1.1 ^ j * p.1.2 ^ l * f p.2
  map_add' f f' := by funext p; simp [mul_add]
  map_smul' c f := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def paired_polynomial_transform (g M : ℕ) (symmetric_lift_of_box : ℕ × ℕ) : Submodule ℂ (period_polynomial_eval_domain g → ℂ) :=
  (weightedHomogeneousSubmodule ℂ (derivation_bidegree g M) symmetric_lift_of_box).map (period_polynomial_eval g M)

private lemma rank_paired_transform_le (hB : polynomial_relation_condition_28) (g M : ℕ) :
    ∃ K : ℝ, ∀ j l : ℕ, Module.rank ℂ (paired_polynomial_transform g M (j, l)) ≤
      ((⌊K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)⌋₊ : ℕ) : Cardinal) := by
  classical
  obtain ⟨K, hK⟩ := hB g M
  refine ⟨K, fun j l => rank_le fun s hs => ?_⟩
  have hpre : ∀ i : s, ∃ P ∈ weightedHomogeneousSubmodule ℂ (derivation_bidegree g M) (j, l),
      period_polynomial_eval g M P = ((i : paired_polynomial_transform g M (j, l)) : _) :=
    fun i => Submodule.mem_map.mp (i : paired_polynomial_transform g M (j, l)).2
  choose P h_loc_5735 hP using hpre
  have h_inj_2 : Function.Injective P := by
    intro a b hab
    have h2 := congrArg (period_polynomial_eval g M) hab
    rw [hP, hP] at h2
    exact Subtype.ext (Subtype.ext h2)
  have eval_weighted_homogeneous_smul_1 : ∀ i : s, siegel_function_pullback g j l
      (fun p => aeval (theta_parameter_family M p.1.1 p.2) (P i)) =
        ((i : paired_polynomial_transform g M (j, l)) : _) := by
    intro i
    rw [← hP i]
    funext p
    simp only [siegel_function_pullback, LinearMap.coe_mk, AddHom.coe_mk, aeval_scaled_theta_coordinates, theta_parameter_family]
    rw [aeval_bihomogeneous_smul_1
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mp (h_loc_5735 i))]
  have h_linIndep_10 : LinearIndependent ℂ
      (fun i : s => fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ) =>
        aeval (theta_parameter_family M p.1.1 p.2) (P i)) := by
    apply LinearIndependent.of_comp (siegel_function_pullback g j l)
    have := hs.map' (paired_polynomial_transform g M (j, l)).subtype (Submodule.ker_subtype _)
    convert this using 1
    funext i
    exact eval_weighted_homogeneous_smul_1 i
  let t := Finset.univ.image P
  let e : s ≃ t := Equiv.ofBijective
    (fun i => ⟨P i, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩)
    ⟨fun a b h => h_inj_2 (congrArg Subtype.val h), fun G => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp G.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have h_linIndep_69 : LinearIndependent ℂ
      (fun G : t => fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel_1 τ} × (Fin g → ℂ) =>
        aeval (theta_parameter_family M p.1.1 p.2) G.1) :=
    (linearIndependent_equiv e).mp h_linIndep_10
  have hhom : ∀ G ∈ t, G.IsWeightedHomogeneous (derivation_bidegree g M) (j, l) := by
    intro G hG
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hG
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (h_loc_5735 i)
  have hcard : t.card = s.card := by
    rw [Finset.card_image_of_injective _ h_inj_2, Finset.card_univ, Fintype.card_coe]
  have hbound := hK j l t hhom h_linIndep_69
  rw [hcard] at hbound
  exact Nat.le_floor hbound

private lemma rank_finset_sup_le {ι V : Type} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (W : ι → Submodule ℂ V) (b : ι → ℕ)
    (h : ∀ j ∈ s, Module.rank ℂ (W j) ≤ (b j : Cardinal)) :
    Module.rank ℂ ↥(s.sup W) ≤ ((∑ j ∈ s, b j : ℕ) : Cardinal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, Nat.cast_add]
    exact (Submodule.rank_add_le_rank_add_rank _ _).trans
      (add_le_add (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma transform_mem_bidegree_sup {g M E : ℕ}
    {P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ} (hP : P.totalDegree ≤ E) :
    period_polynomial_eval g M P ∈
      (Finset.range (E + 1) ×ˢ Finset.range (E + 1)).sup (paired_polynomial_transform g M) := by
  classical
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ c, d (Sum.inl c) + ∑ c, d (Sum.inr c) ≤ E := by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h
    omega
  have hjl : (∑ c, d (Sum.inl c), ∑ c, d (Sum.inr c)) ∈
      Finset.range (E + 1) ×ˢ Finset.range (E + 1) := by
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  refine Finset.le_sup (f := paired_polynomial_transform g M) hjl (Submodule.mem_map.mpr ⟨_, ?_, rfl⟩)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr
    (isWeightedHomogeneous_monomial _ _ _ (bidegree_weight_eq_pair d))

private lemma linear_independent_transformed_monomials {g M N : ℕ}
    (q : Fin N → MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (eva_108 : ∀ R : MvPolynomial (Fin N) ℂ, R ≠ 0 → aeval q R ∉ rank_relation_ideal g M) (m : ℕ) :
    LinearIndependent ℂ
      (fun α : Fin N → Fin (m + 1) => period_polynomial_eval g M (∏ i, q i ^ (α i : ℕ))) := by
  have hmono : LinearIndependent ℂ
      (fun α : Fin N → Fin (m + 1) => (∏ i, X i ^ (α i : ℕ) : MvPolynomial (Fin N) ℂ)) := by
    have hinj : Function.Injective
        (fun α : Fin N → Fin (m + 1) => Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))) := by
      intro a b h
      funext i
      exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
    convert (basisMonomials (Fin N) ℂ).linearIndependent.comp _ hinj using 1
    funext α
    simp only [Function.comp_apply, coe_basisMonomials, monomial_eq, C_1, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [Fintype.linearIndependent_iff] at hmono ⊢
  intro c hc α
  refine hmono c ?_ α
  by_contra hR
  apply eva_108 _ hR
  rw [rank_relation_ideal, mem_vanishingIdeal_iff]
  rintro x ⟨τ, hτ, z, s, r, rfl⟩
  have h := congrFun hc ((s, r), (⟨τ, hτ⟩, z))
  simpa [aeval_scaled_theta_coordinates, map_sum, map_prod, map_pow, aeval_X] using h

private lemma total_degree_prod_pow_le_2 {σ : Type} {N e m : ℕ} (q : Fin N → MvPolynomial σ ℂ)
    (hq : ∀ i, (q i).totalDegree ≤ e) (α : Fin N → Fin (m + 1)) :
    (∏ i, q i ^ (α i : ℕ)).totalDegree ≤ N * e * m := by
  calc (∏ i, q i ^ (α i : ℕ)).totalDegree
      ≤ ∑ i, (q i ^ (α i : ℕ)).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, (α i : ℕ) * (q i).totalDegree := Finset.sum_le_sum fun i _ => totalDegree_pow _ _
    _ ≤ ∑ _i : Fin N, m * e :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.lt_succ_iff.mp (α i).2) (hq i)
    _ = N * e * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

private lemma mul_pow_lt_succ_pow {C : ℝ} {m : ℕ} (n : ℕ) (hm : C < m) (hm1 : 1 ≤ m) :
    C * (m : ℝ) ^ (n + 1) < ((m : ℝ) + 1) ^ (n + 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc C * (m : ℝ) ^ (n + 1) < (m : ℝ) * (m : ℝ) ^ (n + 1) :=
        mul_lt_mul_of_pos_right hm (pow_pos hm0 _)
    _ = (m : ℝ) ^ (n + 2) := by ring
    _ < ((m : ℝ) + 1) ^ (n + 2) := pow_lt_pow_left₀ (by linarith) hm0.le (by omega)

private lemma dimension_bound_of_paired_rank {g M n : ℕ}
    (q : Fin (n + 3) → MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (eva_108 : ∀ R : MvPolynomial (Fin (n + 3)) ℂ, R ≠ 0 → aeval q R ∉ rank_relation_ideal g M) (K : ℝ)
    (hK : ∀ j l : ℕ, Module.rank ℂ (paired_polynomial_transform g M (j, l)) ≤
      ((⌊K * ((j + l + 1 : ℕ) : ℝ) ^ n⌋₊ : ℕ) : Cardinal)) : False := by
  set e : ℕ := 1 + ∑ i, (q i).totalDegree with he
  have h_loc_5649 : ∀ i, (q i).totalDegree ≤ e := fun i => by
    have := Finset.single_le_sum (f := fun i => (q i).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  set C : ℝ := (1 + max K 0) * (4 * ((n : ℝ) + 3) * e) ^ (n + 2) with hC
  set m : ℕ := ⌈C⌉₊ + 1 with hm
  set E : ℕ := (n + 3) * e * m with hE
  set S := (Finset.range (E + 1) ×ˢ Finset.range (E + 1)).sup (paired_polynomial_transform g M) with hS'
  have hmem : ∀ α : Fin (n + 3) → Fin (m + 1), period_polynomial_eval g M (∏ i, q i ^ (α i : ℕ)) ∈ S :=
    fun α => transform_mem_bidegree_sup (total_degree_prod_pow_le_2 q h_loc_5649 α)
  have hli := linear_independent_transformed_monomials q eva_108 m
  have hcard : (((m + 1) ^ (n + 3) : ℕ) : Cardinal) ≤ Module.rank ℂ S := by
    have h_linIndep_29 : LinearIndependent ℂ (fun α => (⟨_, hmem α⟩ : S)) :=
      LinearIndependent.of_comp S.subtype hli
    have := h_linIndep_29.cardinal_le_rank
    simpa [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin] using this
  let b : ℕ × ℕ → ℕ := fun symmetric_lift_of_box => ⌊K * ((symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 : ℕ) : ℝ) ^ n⌋₊
  have hrank := rank_finset_sup_le (Finset.range (E + 1) ×ˢ Finset.range (E + 1))
    (paired_polynomial_transform g M) b fun symmetric_lift_of_box _ => hK symmetric_lift_of_box.1 symmetric_lift_of_box.2
  have log_height_nat_cast_le_finrank_mul : (m + 1) ^ (n + 3) ≤ ∑ symmetric_lift_of_box ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b symmetric_lift_of_box :=
    Nat.cast_le.mp (hcard.trans hrank)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hb : ∀ symmetric_lift_of_box ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1),
      (b symmetric_lift_of_box : ℝ) ≤ max K 0 * (2 * (E : ℝ) + 2) ^ n := by
    intro symmetric_lift_of_box hjl
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hjl
    have h_le_5530 : ((symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 : ℕ) : ℝ) ≤ 2 * (E : ℝ) + 2 := by
      have := Finset.mem_range.mp h1
      have := Finset.mem_range.mp h2
      have : symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 ≤ 2 * E + 2 := by omega
      exact_mod_cast this
    have ten_101 : ((symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 : ℕ) : ℝ) ^ n ≤ (2 * (E : ℝ) + 2) ^ n :=
      pow_le_pow_left₀ (by positivity) h_le_5530 n
    rcases le_or_gt (K * ((symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 : ℕ) : ℝ) ^ n) 0 with hneg | hpos
    · simp only [b]
      rw [Nat.floor_of_nonpos hneg, Nat.cast_zero]
      positivity
    · calc (b symmetric_lift_of_box : ℝ) ≤ K * ((symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 : ℕ) : ℝ) ^ n := Nat.floor_le hpos.le
        _ ≤ max K 0 * ((symmetric_lift_of_box.1 + symmetric_lift_of_box.2 + 1 : ℕ) : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max K 0 * (2 * (E : ℝ) + 2) ^ n := mul_le_mul_of_nonneg_left ten_101 hK0
  have hm1 : 1 ≤ m := by omega
  have he1 : 1 ≤ e := by omega
  have double_block_equiv_1 : 2 * (E : ℝ) + 2 ≤ 4 * ((n : ℝ) + 3) * e * m := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 3) * e * m := by
      have : 1 ≤ (n + 3) * e * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have h2 : (E : ℝ) = ((n : ℝ) + 3) * e * m := by simp [hE]
    linarith
  have hsum : ((∑ symmetric_lift_of_box ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b symmetric_lift_of_box : ℕ) : ℝ) ≤
      C * (m : ℝ) ^ (n + 2) := by
    push_cast
    calc ∑ symmetric_lift_of_box ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), (b symmetric_lift_of_box : ℝ)
        ≤ ∑ h_arg_13167 ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1),
            max K 0 * (2 * (E : ℝ) + 2) ^ n := Finset.sum_le_sum hb
      _ = ((E : ℝ) + 1) * ((E : ℝ) + 1) * (max K 0 * (2 * (E : ℝ) + 2) ^ n) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * (E : ℝ) + 2) * (2 * (E : ℝ) + 2) * (max K 0 * (2 * (E : ℝ) + 2) ^ n) := by
          have h_loc_1940 : (0 : ℝ) ≤ E := E.cast_nonneg
          have h_loc_108 : ((E : ℝ) + 1) * ((E : ℝ) + 1) ≤ (2 * (E : ℝ) + 2) * (2 * (E : ℝ) + 2) := by
            nlinarith
          exact mul_le_mul_of_nonneg_right h_loc_108 (mul_nonneg hK0 (pow_nonneg (by linarith) _))
      _ = max K 0 * (2 * (E : ℝ) + 2) ^ (n + 2) := by ring
      _ ≤ (1 + max K 0) * (4 * ((n : ℝ) + 3) * e * m) ^ (n + 2) := by
          have h_loc_1940 : (0 : ℝ) ≤ E := E.cast_nonneg
          exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) double_block_equiv_1 _)
            (pow_nonneg (by linarith) _) (by linarith)
      _ = C * (m : ℝ) ^ (n + 2) := by rw [hC, mul_pow]; ring
  have mem_of_coeff_mem : C < m := by
    rw [hm]
    push_cast
    linarith [Nat.le_ceil C]
  have hlt := mul_pow_lt_succ_pow (n + 1) mem_of_coeff_mem hm1
  have h_loc_17422 : ((m : ℝ) + 1) ^ (n + 3) ≤
      ((∑ symmetric_lift_of_box ∈ Finset.range (E + 1) ×ˢ Finset.range (E + 1), b symmetric_lift_of_box : ℕ) : ℝ) := by
    exact_mod_cast log_height_nat_cast_le_finrank_mul
  linarith

theorem polynomial_relation_condition_is_satisfied : polynomial_dependence_of_dimension_bound := by
  intro hB g M q
  by_contra eva_108
  push Not at eva_108
  obtain ⟨K, hK⟩ := rank_paired_transform_le hB g M
  exact dimension_bound_of_paired_rank q eva_108 K hK

end w_arith.AbelianHeights_1
