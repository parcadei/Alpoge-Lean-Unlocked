module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Polynomial Finset ProperIntegralVariety w_arith.V.SchemeSetting_1

namespace is_nonarchimedean_place

section Norms
variable (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hL

private theorem place_bound_mono_of_dvd_1 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

private theorem bound_two_pow_mul (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n *
    N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

private theorem place_norm_one : w.norm 1 = 1 := by
  obtain ⟨hm, -, -, hz, -⟩ := (hL F).1 w 1 1
  have eva_108 : w.norm 1 ≠ 0 := fun h => one_ne_zero (hz.1 h)
  rw [mul_one] at hm
  exact (mul_eq_left₀ eva_108).1 hm.symm

private theorem norm_pow_eq_norm_combine (y : F) (n : ℕ) : w.norm (y ^ n) = w.norm y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, place_norm_one hL]
  | succ n ih => rw [pow_succ, ((hL F).1 w _ _).1, ih, pow_succ]

private theorem norm_homogeneous_sum_le (x : ℕ → F) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hx : ∀ m < n, w.norm (x m)
    ≤ M) :
    w.norm (∑ m ∈ range n, x m) ≤ w.bound 2 ^ n * M := by
  induction n with
  | zero => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | succ n ih =>
    have hb := ((hL F).2.1 w 2 2).1
    rw [sum_range_succ]
    calc w.norm (∑ m ∈ range n, x m + x n)
        ≤ w.bound 2 * max (w.norm (∑ m ∈ range n, x m)) (w.norm (x n)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ n * M) :=
          mul_le_mul_of_nonneg_left (max_le (ih fun m hm => hx m (hm.trans n.lt_succ_self))
            ((hx n n.lt_succ_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hb))))
            (zero_le_one.trans hb)
      _ = w.bound 2 ^ (n + 1) * M := by ring

private theorem root_norm_bound (n : ℕ) (hn : 0 < n) (y : F) (d : ℕ → F) (A : ℝ) (hA : 1 ≤ A)
    (hd : ∀ m < n, w.norm (d m) ≤ A) (h : y ^ n = ∑ m ∈ range n, d m * y ^ m) :
    w.norm y ≤ w.bound 2 ^ n * A := by
  have hb := ((hL F).2.1 w 2 2).1
  have h1 : 1 ≤ w.bound 2 ^ n * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hA
  by_cases hr : w.norm y ≤ 1
  · exact hr.trans h1
  rw [not_le] at hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum := norm_homogeneous_sum_le hL w (fun m => d m * y ^ m) (A * w.norm y ^ n)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hr.le) _)) (n + 1) fun m hm
        => by
      rw [((hL F).1 w _ _).1, norm_pow_eq_norm_combine hL]
      exact mul_le_mul (hd m hm) (pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.1 hm))
        (pow_nonneg (zero_le_one.trans hr.le) _) (zero_le_one.trans hA)
  rw [← h, norm_pow_eq_norm_combine hL] at hsum
  have key : w.norm y * w.norm y ^ n ≤ (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by
    calc w.norm y * w.norm y ^ n = w.norm y ^ (n + 1) := by ring
      _ ≤ w.bound 2 ^ (n + 1) * (A * w.norm y ^ n) := hsum
      _ = (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by ring
  exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hr) _)

end Norms

section Integral
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]

private theorem exists_power_relation_over_adjoin {ι : Type} (T : ι → K) (g : K)
    (hg : ∀ O : ValuationSubring K, (∀ j, T j ∈ O) → (∀ c, algebraMap k K c ∈ O) → g ∈ O) :
    ∃ (n : ℕ) (d : ℕ → K), 0 < n ∧ (∀ m, d m ∈ Algebra.adjoin k (Set.range T)) ∧
      g ^ n = ∑ m ∈ range n, d m * g ^ m := by
  set S := Set.range T ∪ Set.range (algebraMap k K)
  have hint : IsIntegral (Subring.closure S) g := by
    have h : g ∈ (integralClosure (Subring.closure S) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      exact hg O (fun j => hO (Or.inl ⟨j, rfl⟩)) fun c => hO (Or.inr ⟨c, rfl⟩)
    exact h
  obtain ⟨p, hp, exi_115⟩ := hint
  have hle : Subring.closure S ≤ (Algebra.adjoin k (Set.range T)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · exact Subalgebra.algebraMap_mem _ c
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0
    rw [h0, eval₂_one] at exi_115
    exact one_ne_zero exi_115
  refine ⟨p.natDegree, fun m => -((p.coeff m : Subring.closure S) : K), hn,
    fun m => neg_mem (hle (p.coeff m).2), ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at exi_115
  simp only [neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right exi_115

end Integral

section AffineRatioCover
variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem formal_series_relation_on_chart {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht :
    HomogeneousVanishingPoint U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : formal_series_relation x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

private theorem valuation_chart_comparison (hC : is_etale_at_place_1) (hU : unique_center_of_dominating_valuation) {U U' :
    V.X.affineOpens} {s s' : ℕ}
    {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : HomogeneousVanishingPoint U t) (ht' : HomogeneousVanishingPoint U' t')
    (eva_108 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1) (O : ValuationSubring V.K)
    (hO : ∀ j, Sum.elim t t' j ∈ O) (hk : ∀ c, algebraMap k V.K c ∈ O) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, formal_series_relation x g → g ∈ O := by
  have hadj : ∀ {r : ℕ} (u : Fin r → V.K), (∀ j, u j ∈ O) → ∀ f ∈ Algebra.adjoin k (Set.range u),
      f ∈ O := by
    intro r u hu f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
    | algebraMap c => exact hk c
    | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
  obtain ⟨x, hx, hdx⟩ := hC k V U O eva_108 fun f hf =>
    hadj t (fun j => hO (Sum.inl j)) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hadj t' (fun j => hO (Sum.inr j)) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

private theorem local_generators_associated {D : V.CartierDivisor} {U U' : V.X.affineOpens} {f f' : V.K} (hf :
    D.regular_on_affine U f)
    (hf' : D.regular_on_affine U' f') {x : V.X} (hx : x ∈ U.1) (hx' : x ∈ U'.1) : is_unit_at x (f' / f)
        := by
  have h := (hf' x hx').mul (hf x hx).exi_104
  have he := D.cartier_eqn_ne_zero x
  convert h using 1
  rw [inv_div, div_mul_div_cancel₀ he]

end AffineRatioCover

section Values
variable {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F] [Algebra k F]

private theorem theta_evaluation_formula (P : V.FieldValuedPoint F) {g : V.K} (hg : formal_series_relation P.pt g) (n : ℕ) :
    P.value_1 (g ^ n) = P.value_1 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), FieldValuedPoint.stalk_closed_point_to_apply, map_one]
  | succ n ih =>
    rw [pow_succ, P.theta_eq_base_mul_eval ((localRing_1 P.pt).pow_mem hg n) hg, ih, pow_succ]

private theorem function_field_specialization (P : V.FieldValuedPoint F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, formal_series_relation P.pt (u i)) : P.value_1 (∑ i ∈ S, u i) = ∑ i ∈ S, P.value_1 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), FieldValuedPoint.stalk_closed_point_to_apply, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, P.value_derivation_add (hu a) ((localRing_1 P.pt).sum_mem fun i _ => hu
        i), ih]

private theorem map_power_relation (P : V.FieldValuedPoint F) {g : V.K} {d : ℕ → V.K} {n : ℕ} (hg : formal_series_relation P.pt g)
    (hd : ∀ m, formal_series_relation P.pt (d m)) (h : g ^ n = ∑ m ∈ range n, d m * g ^ m) :
    P.value_1 g ^ n = ∑ m ∈ range n, P.value_1 (d m) * P.value_1 g ^ m := by
  have hm : ∀ m, formal_series_relation P.pt (d m * g ^ m) := fun m =>
    (localRing_1 P.pt).mul_mem (hd m) ((localRing_1 P.pt).pow_mem hg m)
  have := congrArg P.value_1 h
  rw [theta_evaluation_formula P hg, function_field_specialization P _ hm] at this
  rw [this]
  exact sum_congr rfl fun m _ => by rw [P.theta_eq_base_mul_eval (hd m) ((localRing_1 P.pt).pow_mem hg m),
      theta_evaluation_formula P hg]

end Values

private theorem homogeneous_vanishing_comparison (hL : AbsoluteValueExtensionLaws) (h_loc_24806 : number_field_valuation_condition_115) (hC : is_etale_at_place_1) (hU
    : unique_center_of_dominating_valuation)
    {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {U U' : V.X.affineOpens} {s s' : ℕ} {t :
        Fin s → V.K}
    {t' : Fin s' → V.K} (ht : HomogeneousVanishingPoint U t) (ht' : HomogeneousVanishingPoint U' t') (hne' : ∃ x, x ∈ U'.1)
    {D : V.CartierDivisor} {f f' : V.K} (hf : D.regular_on_affine U f) (hf' : D.regular_on_affine U' f') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value_1 (t' j)) ≤ w.bound N) →
          w.norm (P.value_1 (f' / f)) ≤ w.bound M ∧ w.norm (P.value_1 (f / f')) ≤ w.bound M := by
  by_cases eva_108 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ eva_108⟩
  set T : Fin s ⊕ Fin s' → V.K := Sum.elim t t'
  have hmem : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → formal_series_relation x g) →
      ∀ O : ValuationSubring V.K, (∀ j, T j ∈ O) → (∀ c, algebraMap k V.K c ∈ O) → g ∈ O := by
    intro g hg O hO hk
    obtain ⟨x, hx, hx', h_loc_13692⟩ := valuation_chart_comparison hC hU ht ht' eva_108 hne' O hO hk
    exact h_loc_13692 g (hg x hx hx')
  have bounded_field_representation_one : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → formal_series_relation x g) → ∃ M : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F),
        (∀ j, formal_series_relation P.pt (T j)) → (∀ j, w.norm (P.value_1 (T j)) ≤ w.bound N) → formal_series_relation
            P.pt g →
          w.norm (P.value_1 g) ≤ w.bound M := by
    intro g hg
    obtain ⟨n, d, hn, hd, heq⟩ := exists_power_relation_over_adjoin (k := k) T g (hmem g hg)
    choose Non_101 h_loc_1758 using fun m => h_loc_24806 k V _ T (d m) (hd m) N
    refine ⟨2 ^ n * ∏ m ∈ range n, Non_101 m, fun F _ _ _ P w hreg noe_100 h_loc_5630 => ?_⟩
    have com_102 := map_power_relation P h_loc_5630 (fun m => (h_loc_1758 m F P w hreg noe_100).1) heq
    rw [← bound_two_pow_mul hL]
    refine root_norm_bound hL w n hn _ _ _ ((hL F).2.1 w _ 1).1 (fun m hm => ?_) com_102
    exact (h_loc_1758 m F P w hreg noe_100).2.trans (place_bound_mono_of_dvd_1 hL w (dvd_prod_of_mem _ (mem_range.2 hm)))
  obtain ⟨M₁, hM₁⟩ := bounded_field_representation_one (f' / f) fun x hx hx' => (local_generators_associated hf hf' hx hx').2.1
  obtain ⟨M₂, hM₂⟩ := bounded_field_representation_one (f / f') fun x hx hx' => (local_generators_associated hf' hf hx' hx).2.1
  refine ⟨M₁ * M₂, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hreg : ∀ j, formal_series_relation P.pt (T j) := by
    rintro (j | j)
    · exact formal_series_relation_on_chart ht j hP
    · exact formal_series_relation_on_chart ht' j hP'
  have noe_100 : ∀ j, w.norm (P.value_1 (T j)) ≤ w.bound N := by
    rintro (j | j)
    · exact hb j
    · exact hb' j
  exact ⟨(hM₁ F P w hreg noe_100 (local_generators_associated hf hf' hP hP').2.1).trans
      (place_bound_mono_of_dvd_1 hL w (dvd_mul_right _ _)),
    (hM₂ F P w hreg noe_100 (local_generators_associated hf' hf hP' hP).2.1).trans (place_bound_mono_of_dvd_1 hL w
        (dvd_mul_left _ _))⟩

end is_nonarchimedean_place

open is_nonarchimedean_place in
theorem nonarchimedean_place_property : is_nonarchimedean_place := by
  intro hL h_loc_24806 hC hU k _ _ V q s 𝒜 D f l hf h_loc_2824 x
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, f i₀, s, 𝒜.t i₀, hx, hf i₀, 𝒜.exists_derivation_test_family i₀, fun N => ?_⟩
  choose M hM using fun i => homogeneous_vanishing_comparison hL h_loc_24806 hC hU (𝒜.exists_derivation_test_family i) (𝒜.exists_derivation_test_family i₀)
      ⟨x, hx⟩
    (hf i) (hf i₀) N
  refine ⟨∏ i, M i, fun F _ _ _ P w hP hsupp noe_100 => ?_⟩
  obtain ⟨i, hi, hl⟩ := h_loc_2824 F P w
  have hti : ∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ w.bound N :=
    hi.2 i₀ hP _ ((hL F).2.1 w N 1).1 noe_100
  obtain ⟨h₁, h₂⟩ := hM i F P w hi.1 hP hti noe_100
  have hdvd := place_bound_mono_of_dvd_1 hL w (dvd_prod_of_mem M (mem_univ i))
  have h_mem_2474 : is_unit_at P.pt (D.eqn P.pt) := by
    by_contra h
    exact hsupp h
  have hui : is_unit_at P.pt (f i) := by
    have := (hf i P.pt hi.1).mul h_mem_2474
    rwa [div_mul_cancel₀ _ (D.cartier_eqn_ne_zero _)] at this
  have hg := local_generators_associated (hf i) (hf i₀) hi.1 hP
  have com_102 : P.value_1 (f i₀) = P.value_1 (f i₀ / f i) * P.value_1 (f i) := by
    rw [← P.theta_eq_base_mul_eval hg.2.1 hui.2.1, div_mul_cancel₀ _ hui.1]
  have hinv : P.value_1 (f i / f i₀) = (P.value_1 (f i₀ / f i))⁻¹ := by
    rw [← P.value_inv_of_ne_zero hg, inv_div]
  have h_loc_11455 := (hL F).1 w
  have hpos : 0 < w.norm (P.value_1 (f i₀ / f i)) :=
    lt_of_le_of_ne (h_loc_11455 _ 0).2.2.1 fun h => (P.value_ne_zero_iff_is_unit_at_1.2 hg) ((h_loc_11455 _ 0).2.2.2.1.1
        h.symm)
  have h_lt_805 : 0 < w.norm (P.value_1 (f i)) :=
    lt_of_le_of_ne (h_loc_11455 _ 0).2.2.1 fun h => (P.value_ne_zero_iff_is_unit_at_1.2 hui) ((h_loc_11455 _ 0).2.2.2.1.1
        h.symm)
  rw [hl, com_102, (h_loc_11455 _ _).1, Real.log_mul hpos.ne' h_lt_805.ne',
    show ∀ a b : ℝ, -a + (b + a) = b from fun a b => by ring]
  rw [hinv, (h_loc_11455 _ 0).2.1] at h₂
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) (h₂.trans hdvd)
  · exact Real.log_le_log hpos (h₁.trans hdvd)

end w_arith.MonotoneChainCompleteness
