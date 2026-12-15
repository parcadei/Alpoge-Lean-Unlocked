module
public import P.BombieriLangConjecture_M17540

@[expose] public section

namespace w_arith.V.SchemeSetting_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma regular_on_of_subset {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm_1 k K n m}
    (hω : IsRegularOn_1 k n m S ω) : IsRegularOn_1 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private lemma exists_finset_regular_on {n m : ℕ} {S : Set K} {ω : PluriForm_1 k K n m}
    (hω : IsRegularOn_1 k n m S ω) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ IsRegularOn_1 k n m (G : Set K) ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  refine ⟨Finset.univ.image c ∪
    Finset.univ.image (fun p : Fin t × Fin m × Fin n => z p.1 p.2.1 p.2.2), ?_, t, c, z, ?_, ?_,
    rfl⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact hc a
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hz _ _ _
  · intro a
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro a e i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, e, i), Finset.mem_univ _, rfl⟩)

private lemma exists_finset_regular_on_family {n m r : ℕ} {S : Set K}
    {ω : Fin r → PluriForm_1 k K n m} (hω : ∀ i, IsRegularOn_1 k n m S (ω i)) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ ∀ i, IsRegularOn_1 k n m (G : Set K) (ω i) := by
  classical
  choose G h_le_6322 hG using fun i => exists_finset_regular_on (hω i)
  refine ⟨Finset.univ.biUnion G, ?_, fun i => regular_on_of_subset ?_ (hG i)⟩
  · intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    exact h_le_6322 i hi
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩

private def valuation_subring_ultralimit_1 {ι : Type} (U : Ultrafilter ι) (O : ι → ValuationSubring K) :
    ValuationSubring K where
  carrier := {y | ∀ᶠ j in (U : Filter ι), y ∈ O j}
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun j => (O j).one_mem
  add_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun j => (O j).zero_mem
  neg_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => neg_mem h
  mem_or_inv_mem' := fun y =>
    (Ultrafilter.eventually_or (f := U)).mp
      (Filter.Eventually.of_forall fun j => (O j).mem_or_inv_mem y)

private lemma exists_finite_valuation_cover_1 (P : Finset K → Prop)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      ∃ G, P G ∧ (G : Set K) ⊆ O) :
    ∃ F : Finset (Finset K), (∀ G ∈ F, P G) ∧ ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → ∃ G ∈ F, (G : Set K) ⊆ O := by
  classical
  by_contra eva_108
  have key : ∀ F : Finset (Finset K), ∃ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) ∧ ∀ G ∈ F, P G → ¬ (G : Set K) ⊆ O := by
    intro F
    by_contra h
    push Not at h
    refine eva_108 ⟨F.filter P, fun G hG => (Finset.mem_filter.mp hG).2, fun O hO => ?_⟩
    obtain ⟨G, h_loc_23403, hPG, h_loc_18737⟩ := h O hO
    exact ⟨G, Finset.mem_filter.mpr ⟨h_loc_23403, hPG⟩, h_loc_18737⟩
  choose O h_loc_852 hO using key
  let U : Ultrafilter (Finset (Finset K)) := Ultrafilter.of Filter.atTop
  let L : ValuationSubring K := valuation_subring_ultralimit_1 U O
  obtain ⟨G, hPG, h_loc_23519⟩ := hP L fun a => Filter.Eventually.of_forall fun F => h_loc_852 F a
  have h1 : ∀ᶠ F in (U : Filter (Finset (Finset K))), (G : Set K) ⊆ O F := by
    have h : ∀ y ∈ G, ∀ᶠ F in (U : Filter (Finset (Finset K))), y ∈ O F := fun y hy => h_loc_23519 hy
    exact ((Filter.eventually_all_finset G).mpr h).mono fun F hF y hy => hF y hy
  have h2 : ∀ᶠ F in (U : Filter (Finset (Finset K))), G ∈ F :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {G}).mono fun F hF => hF (Finset.mem_singleton_self G))
  obtain ⟨F, dimension_eq, dimension_eq_1⟩ := (h1.and h2).exists
  exact hO F G dimension_eq_1 hPG dimension_eq

private noncomputable def coordinate_expression {N : ℕ} (g : Fin N → K) (b : ℕ) : K :=
  ∏ j : Fin N, if b.testBit j then g j else 1

private lemma bit_prod_zero {N : ℕ} (g : Fin N → K) : coordinate_expression g 0 = 1 := by
  simp [coordinate_expression]

private lemma bit_prod_two_pow {N : ℕ} (g : Fin N → K) (j : Fin N) :
    coordinate_expression g (2 ^ (j : ℕ)) = g j := by
  simp [coordinate_expression, Nat.testBit_two_pow, Fin.val_inj]

private lemma indexed_product_ne_zero {N : ℕ} {g : Fin N → K} (hg : ∀ j, g j ≠ 0) (b : ℕ) :
    coordinate_expression g b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hg j
  · exact one_ne_zero

private lemma bit_prod_xor_two_pow {N : ℕ} (g : Fin N → K) (b : ℕ) (j : Fin N) :
    coordinate_expression g (b ^^^ 2 ^ (j : ℕ)) * (if b.testBit j then g j else 1) =
      coordinate_expression g b * (if b.testBit j then 1 else g j) := by
  unfold coordinate_expression
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin N => if b.testBit i then g i else 1)
      (Finset.mem_univ j)]
  have h_mem_588 : ∏ i ∈ Finset.univ.erase j, (if (b ^^^ 2 ^ (j : ℕ)).testBit i then g i else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b.testBit i then g i else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hi (Fin.ext h.symm)
    simp [Nat.testBit_xor, hij]
  rw [h_mem_588]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases b.testBit j <;> simp <;> ring

private lemma lt_pow_sub_one_add_one {N b : ℕ} (h : b < 2 ^ N) : b < 2 ^ N - 1 + 1 := by
  have := Nat.one_le_two_pow (n := N)
  omega

private noncomputable def joint_affine_model (Y : ProjectiveImageCriterion k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) : ProjectiveImageCriterion k K where
  M := 2 ^ N - 1
  x := fun b => coordinate_expression g b
  x_zero := bit_prod_zero g
  x_ne := fun b => indexed_product_ne_zero hg b
  integral_comparison_eq := by
    refine top_le_iff.mp (Y.integral_comparison_eq ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hY i
    rw [← hj]
    refine ⟨⟨2 ^ (j : ℕ), lt_pow_sub_one_add_one (Nat.pow_lt_pow_right (by norm_num) j.2)⟩,
      ?_⟩
    exact bit_prod_two_pow g j

private lemma generator_or_inv_mem_chart (Y : ProjectiveImageCriterion k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1)) (j : Fin N) :
    (if (b : ℕ).testBit j then (g j)⁻¹ else g j) ∈ (joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b := by
  have hb : (b : ℕ) < 2 ^ N := by have := b.2; have := Nat.one_le_two_pow (n := N); omega
  let b' : Fin (2 ^ N - 1 + 1) := ⟨(b : ℕ) ^^^ 2 ^ (j : ℕ), lt_pow_sub_one_add_one
    (Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) j.2))⟩
  have hmem : coordinate_expression g b' / coordinate_expression g b ∈ (joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b :=
    Algebra.subset_adjoin ⟨b', rfl⟩
  have hx := bit_prod_xor_two_pow g b j
  have h0 := indexed_product_ne_zero hg b
  have h_loc_23187 := indexed_product_ne_zero hg b'
  split_ifs at hx ⊢ with h_mem_1210
  · rw [mul_one] at hx
    rw [← hx, div_mul_cancel_left₀ h_loc_23187] at hmem
    exact hmem
  · rw [mul_one] at hx
    rw [hx, mul_div_cancel_left₀ _ h0] at hmem
    exact hmem

private lemma valuation_center_on_bit_chart (Y : ProjectiveImageCriterion k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1))
    (q : PrimeSpectrum ((joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b)) (O : ValuationSubring K)
    (hq : ∀ a : (joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b, a ∈ q.asIdeal → (a : K) ∈ O.nonunits)
    (G : Finset K) (hG : ∀ y ∈ G, y ≠ 0 → ∃ j, g j = y) (h_loc_18737 : (G : Set K) ⊆ O) :
    (G : Set K) ⊆ (joint_affine_model Y g hg hY).localRing_1 b q := by
  have bounded_field_representation_one : (1 : (joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b) ∉ q.asIdeal :=
    (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨1, bounded_field_representation_one, by simp [hy0]⟩
  obtain ⟨j, rfl⟩ := hG y (Finset.mem_coe.mp hy) hy0
  have hc := generator_or_inv_mem_chart Y g hg hY b j
  split_ifs at hc with h_mem_1210
  · refine ⟨⟨(g j)⁻¹, hc⟩, fun hmem => ?_, ?_⟩
    · rcases (ValuationSubring.inv_mem_nonunits_iff (A := O)).mp (hq _ hmem) with h | h
      · exact hg j h
      · exact h (h_loc_18737 hy)
    · change (g j)⁻¹ * g j ∈ (joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b
      rw [inv_mul_cancel₀ (hg j)]
      exact one_mem _
  · exact ⟨1, bounded_field_representation_one, by simpa using hc⟩

theorem valuation_prime_model_exists : regularity_on_projective_image_local_rings := by
  intro k K _ _ _ n m r ω ⟨Y⟩ hω
  classical
  obtain ⟨F, h_loc_4848, h_arg_5455⟩ := exists_finite_valuation_cover_1 (k := k)
    (fun G : Finset K => ∀ i, IsRegularOn_1 k n m (G : Set K) (ω i)) fun O hO => by
      obtain ⟨G, h_loc_18737, hG⟩ := exists_finset_regular_on_family fun i => hω i O hO
      exact ⟨G, hG, h_loc_18737⟩
  let T : Finset K := (F.biUnion id ∪ Finset.univ.image Y.x).filter (· ≠ 0)
  let g : Fin T.card → K := fun j => (T.equivFin.symm j : K)
  have hg : ∀ j, g j ≠ 0 := fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  have hT : ∀ y ∈ T, ∃ j, g j = y := fun y hy => ⟨T.equivFin ⟨y, hy⟩, by simp [g]⟩
  have hY : ∀ i, ∃ j, g j = Y.x i := fun i => hT _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Y.x_ne i⟩)
  refine ⟨joint_affine_model Y g hg hY, fun i b q => ?_⟩
  obtain ⟨O, h_loc_7295, h_mem_2459⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := ((joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b).toSubring) q.asIdeal q.isPrime.ne_top
  obtain ⟨G, h_loc_23403, h_loc_18737⟩ :=
    h_arg_5455 O fun a => h_loc_7295 (((joint_affine_model Y g hg hY).exists_chart_for_parameter_fiber b).algebraMap_mem a)
  refine regular_on_of_subset (valuation_center_on_bit_chart Y g hg hY b q O
    (fun a ha => h_mem_2459 ⟨a, ha, rfl⟩) G (fun y hy hy0 => hT y (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, h_loc_23403, hy⟩), hy0⟩)) h_loc_18737) (h_loc_4848 G h_loc_23403 i)

end w_arith.V.SchemeSetting_1
