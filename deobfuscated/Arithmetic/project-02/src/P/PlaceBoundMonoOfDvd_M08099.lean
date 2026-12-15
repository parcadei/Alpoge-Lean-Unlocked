module
public import P.LocalValuationCondition_M30898
public import P.EtaleAtPlace_M73874
public import P.EtaleValuation_M46079
public import P.SchemeConditionHolds_M88600
public import P.ExistsLocalReconstruction_M75123
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AlgebraicGeometry NumberField Finset w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace condition_at_finite_places

section Norms
variable (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hL

theorem place_bound_mono_of_dvd_1 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem bound_two_pow_mul (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem norm_homogeneous_sum_le {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem abs_log_sub_le_log_of_comparable {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section AffineRatioCover
variable {k : Type} [Field k] {V : ProperIntegralVariety k}

theorem formal_series_relation_on_chart {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : HomogeneousVanishingPoint U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : formal_series_relation x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem series_relation_of_mem {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ point_function_set Y x) : formal_series_relation x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem local_generator_mem_stalk_ideal {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : regular_on_affine_open Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ point_function_set Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (localRing_1 x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (localRing_1 x).zero_mem

theorem valuation_chart_comparison (hC : is_etale_at_place_1) (hU : unique_center_of_dominating_valuation) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : HomogeneousVanishingPoint U t)
    (ht' : HomogeneousVanishingPoint U' t') (eva_108 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, formal_series_relation x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O eva_108 fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem is_unit_at_prod {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, is_unit_at x (b i)) : is_unit_at x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (is_unit_at x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : formal_series_relation x 1 := (localRing_1 x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem exists_kernel_relation (hC : is_etale_at_place_1) (hU : unique_center_of_dominating_valuation) (hS : function_field_fraction_of_stalk)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : HomogeneousVanishingPoint U t)
    (ht' : HomogeneousVanishingPoint U' t') (eva_108 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : regular_on_affine_open Y U h) (hh' : regular_on_affine_open Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, h_loc_13832, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := valuation_chart_comparison hC hU ht ht' eva_108 hne' B h_loc_13832
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (local_generator_mem_stalk_ideal hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, formal_series_relation y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : is_unit_at x (∏ l, b l) := is_unit_at_prod _ _ fun l _ => hb l
  have h_mem_1689 : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have h_loc_16956 : (⟨_, h_mem_1689⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have h_loc_16179 : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, h_loc_16179⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, h_loc_16956, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end AffineRatioCover

section Values
variable {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F] [Algebra k F]

theorem function_field_specialization (P : V.FieldValuedPoint F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, formal_series_relation P.pt (u i)) : P.value_1 (∑ i ∈ S, u i) = ∑ i ∈ S, P.value_1 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), FieldValuedPoint.stalk_closed_point_to_apply, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.value_derivation_add (hu a) ((localRing_1 P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem local_generator_norm_comparison (hL : AbsoluteValueExtensionLaws) (h_loc_24806 : number_field_valuation_condition_115) (hC : is_etale_at_place_1)
    (hU : unique_center_of_dominating_valuation) (hS : function_field_fraction_of_stalk) {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : HomogeneousVanishingPoint U t)
    (ht' : HomogeneousVanishingPoint U' t') (eva_108 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : regular_on_affine_open Y U h) (hh' : regular_on_affine_open Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value_1 (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.value_1 (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.value_1 (h l)) := by
  choose a ha hsum using exists_kernel_relation hC hU hS ht ht' eva_108 hne' hh hh'
  choose commutator_eq_generator h_loc_24857 using fun j l => h_loc_24806 k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, commutator_eq_generator j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have h_loc_11455 := (hL F).1 w
  have hreg : ∀ i, formal_series_relation P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact formal_series_relation_on_chart ht i hP
    · exact formal_series_relation_on_chart ht' i hP'
  have noe_100 : ∀ i, w.norm (P.value_1 (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have h_loc_9283 : ∀ l, formal_series_relation P.pt (h l) := fun l =>
    series_relation_of_mem (local_generator_mem_stalk_ideal hh hP l)
  set S := ⨆ l, w.norm (P.value_1 (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (h_loc_11455 _ 0).2.2.1
  have hle : ∀ l, w.norm (P.value_1 (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.value_1 (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, commutator_eq_generator j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, function_field_specialization P _ fun l => (localRing_1 P.pt).mul_mem (h_loc_24857 j l F P w hreg noe_100).1 (h_loc_9283 l),
    ← bound_two_pow_mul hL, mul_assoc]
  have := norm_homogeneous_sum_le hL w univ (fun l => P.value_1 (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.theta_eq_base_mul_eval (h_loc_24857 j l F P w hreg noe_100).1 (h_loc_9283 l), (h_loc_11455 _ _).1]
      refine mul_le_mul ((h_loc_24857 j l F P w hreg noe_100).2.trans (place_bound_mono_of_dvd_1 hL w ?_)) (hle l)
        (h_loc_11455 _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => commutator_eq_generator j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, commutator_eq_generator j l) (mem_univ j))
  simpa using this

end condition_at_finite_places

open condition_at_finite_places in
theorem valuation_condition_of_product_formula : condition_at_finite_places := by
  intro hL h_loc_14065 h_loc_24806 h_loc_8050 k _ _ V Y
  obtain ⟨q, s, 𝒜, eva_108, -⟩ := h_loc_14065 k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (h_loc_8050 k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, regular_on_affine_open Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h_loc_2824 := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F) =>
    number_field_valuation_product_condition.exists_local_reconstruction 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.value_1 (H (h_loc_2824 F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.exists_derivation_test_family i₀, fun N => ?_⟩
  choose M hM using fun i => local_generator_norm_comparison hL h_loc_24806 etale_at_place_1 etale_valuation
    scheme_condition_holds (𝒜.exists_derivation_test_family i₀) (𝒜.exists_derivation_test_family i) (eva_108 i₀) (eva_108 i) (hH i₀) (hH i) N
  choose M' hM' using fun i => local_generator_norm_comparison hL h_loc_24806 etale_at_place_1 etale_valuation
    scheme_condition_holds (𝒜.exists_derivation_test_family i) (𝒜.exists_derivation_test_family i₀) (eva_108 i) (eva_108 i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ noe_100 => ?_⟩
  obtain ⟨hc, h_arg_13760⟩ := (h_loc_2824 F P w).choose_spec
  set c := (h_loc_2824 F P w).choose
  have h_le_5233 : ∀ j, w.norm (P.value_1 (𝒜.t c j)) ≤ w.bound N :=
    h_arg_13760 i₀ hP _ ((hL F).2.1 w N 1).1 noe_100
  have h_loc_11455 := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    place_bound_mono_of_dvd_1 hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc noe_100 h_le_5233
  have h₂ := hM' c F P w hc hP h_le_5233 noe_100
  refine abs_log_sub_le_log_of_comparable (Real.iSup_nonneg fun l => (h_loc_11455 _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (h_loc_11455 _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (h_loc_11455 _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (h_loc_11455 _ 0).2.2.1))

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
