module

public import P.ExistsCheckedHeightDataForPolynomial_M94041
public import P.PolynomialRelationOfIndependentSubfami_M80745
public import P.BlockDegreeBound_M17914

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open ValuedSpecialization

open MvPolynomial Encodable w_arith.V.EffectiveForm_1

def weighted_pair_coefficient {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma paired_coordinate_eq_if_even {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    weighted_pair_coefficient G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [weighted_pair_coefficient, hj, hk, dite_true]

lemma paired_coordinate_encoding {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    weighted_pair_coefficient G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      weighted_pair_coefficient G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨hei_103, h_ne_143, h_loc_5483⟩ := hd 0 (by norm_num)
  obtain ⟨h_loc_5274, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at hei_103 h_ne_143 h_loc_5483
  rw [← Nat.add_assoc] at h_loc_5274 h12 h13
  constructor
  · rw [paired_coordinate_eq_if_even G J f v _ j j.2 k k.2 hei_103 h_ne_143]
    simp [h_loc_5483]
  · rw [paired_coordinate_eq_if_even G J f v _ j j.2 k k.2 h_loc_5274 h12]
    simp [h13]

lemma double_block_index_le {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma exists_list_of_boolean_tests {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ distinguished_filtration : List β, distinguished_filtration.length = l.length ∧ (distinguished_filtration.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ distinguished_filtration, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨distinguished_filtration, hlen, szp_100, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: distinguished_filtration, by simp [hlen], by simp [hy, szp_100], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma valuation_cover_of_height_bound (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (complex_span_of_rational_vectors : List (List ℕ)) (h_lt_297 : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < complex_span_of_rational_vectors.length), ∀ m ∈ complex_span_of_rational_vectors[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < complex_span_of_rational_vectors.length), ∀ m ∈ complex_span_of_rational_vectors[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ complex_span_of_rational_vectors.sections, ∃ c : Sea_100 × Sea_100,
      (c.1.search_accepts_1 a && c.2.search_test a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        search_polynomial (c.1.fg_adjoin_and_is_transcendence_basis c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (search_polynomial (c.1.fg_adjoin_and_is_transcendence_basis c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = complex_span_of_rational_vectors.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ complex_span_of_rational_vectors[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have noe_100 : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, h_loc_14659, h_loc_542, hsupp, com_102⟩ :=
    valuation_cover_of_inverse_coordinates hL a B ζ ch noe_100 h_lt_297 (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, h_loc_14659, h_loc_542], hsupp, com_102⟩

theorem valued_polynomial_estimate : polynomial_chart_condition_4 := by
  intro hL K _ _ a n ξ W hWs h_ne_zero_699 exists_det_difference_representation h_loc_19293 J A hA
  classical
  have ring_hom_ext_of_surjective_mod : ∀ j, ∃ C' : EtaleCoordinateChart (fun i : Fin a => ξ i) n, etale_chart_compatible (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => exists_chart_with_difference_ratios (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C h_arg_488 h_arg_14061 using ring_hom_ext_of_surjective_mod
  set G := Finset.univ.sup fun j => n + (C j).s with h_loc_7129
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with h_loc_21268
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with wed_100
  set κ : ℕ → K := weighted_pair_coefficient G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have h_le_3301 : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have h_loc_15230 : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have h_loc_19329 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    aeval_eq_of_eq_on_support ζ ξ (fun t ht => h_le_3301 t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have h_mem_1644 : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    h_loc_19329 f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have h_loc_14439 : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := paired_coordinate_encoding G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, h_loc_15230, h_loc_15230]
    exact ⟨h1, h2⟩
  obtain ⟨bounded_projection_weight, h_loc_17032, h_arg_13344⟩ := exists_passing_search_procedure hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp h_ne_zero_305 h_loc_6066 using h_loc_19293
  set fr : List (Sea_100 × Sea_100) :=
    List.ofFn fun d : Fin L => (height_bounded_search hL (D (κ d)), height_bounded_search hL (p (κ d))) with hfr
  have h_loc_23384 : fr.length = L := List.length_ofFn
  have h_loc_24127 : ∀ d : Fin fr.length, fr[d] = (height_bounded_search hL (D (κ d)), height_bounded_search hL (p (κ d))) :=
    fun d => by simp [hfr]
  have h_loc_24766 : ∀ d : Fin fr.length, search_polynomial fr[d].1 = D (κ d) := fun d => by
    rw [h_loc_24127, search_polynomial_encode]
  have h_loc_6791 : ∀ d : Fin fr.length, search_polynomial fr[d].2 = p (κ d) := fun d => by
    rw [h_loc_24127, search_polynomial_encode]
  have hD' : ∀ d : Fin fr.length, search_polynomial fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [h_loc_24766]; exact hD _
  have hp' : ∀ d : Fin fr.length, search_polynomial fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [h_loc_6791]; exact hp _
  have h_loc_8592 : ∀ d : Fin fr.length, aeval ζ (search_polynomial fr[d].1) ≠ 0 := fun d => by
    rw [h_loc_24766, h_mem_1644 _ (hD _)]; exact h_ne_zero_305 _
  have h_loc_15001 : ∀ d : Fin fr.length,
      aeval ζ (search_polynomial fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (search_polynomial fr[d].2) := fun d => by
    rw [h_loc_24766, h_loc_6791, h_mem_1644 _ (hD _), h_loc_19329 _ (hp _), h_loc_15230]
    exact h_loc_6066 _
  have h_le_415 : aeval ζ (search_polynomial bounded_projection_weight) = 0 := by rw [h_loc_17032, h_loc_19329 _ hWs]; exact h_ne_zero_699
  have h_loc_19213 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → search_polynomial bounded_projection_weight ∣ f :=
    fun f hf h0 => by rw [h_loc_17032]; exact exists_det_difference_representation f hf (by rw [← h_loc_19329 f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => h_le_3301 i (by omega)
  have h_loc_84 : ∀ j : Fin J, ∃ CC : height_space, CC.exists_finite_bihomogeneous_relations = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.affine_chart_of_stalk_condition a (a + n) = true ∧ ∀ q ∈ CC.height_search_procedures,
        search_polynomial q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (search_polynomial q) = 0 := by
    intro j
    refine etale_chart_eval_relations hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [block_degree_bound_inr]
      have := (h_loc_14439 j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [block_degree_bound_inr]
      have := (h_loc_14439 j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [h_le_3301 t (by omega)]
      exact h_arg_14061 j t
  choose CC h_arg_9149 h_arg_502 h_arg_273 using h_loc_84
  set complex_span_of_rational_vectors : List (List ℕ) := (List.ofFn CC).map fun C => C.exists_finite_bihomogeneous_relations.map (· + 1) with h_loc_6968
  have h_loc_15808 : complex_span_of_rational_vectors.length = J := by simp [h_loc_6968]
  have h_loc_2825 : ∀ (i : ℕ) (hi : i < complex_span_of_rational_vectors.length), ∀ m ∈ complex_span_of_rational_vectors[i],
      ∃ k : Fin (n + (C ⟨i, h_loc_15808 ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [h_loc_6968, List.getElem_map, List.getElem_ofFn, h_arg_9149, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have h_loc_14894 : ∀ (i : ℕ) (hi : i < complex_span_of_rational_vectors.length), ∀ m ∈ complex_span_of_rational_vectors[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := h_loc_2825 i hi m hm
    have h1 := double_block_index_le (G := G) (h_loc_15808 ▸ hi) (hG ⟨i, h_loc_15808 ▸ hi⟩)
    have h2 := k.2
    have h3 := (h_loc_14439 ⟨i, h_loc_15808 ▸ hi⟩ k).2
    refine ⟨by omega, by rw [h_loc_23384]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have h_loc_7670 : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < complex_span_of_rational_vectors.length), ∀ m ∈ complex_span_of_rational_vectors[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have h_loc_12522 : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hA O h_loc_12522
    have hC := (h_arg_488 eventually_eq_of_equal_invariants).2 O h_loc_12522 hj0
    refine ⟨eventually_eq_of_equal_invariants, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := h_loc_2825 eventually_eq_of_equal_invariants (by omega) m hm
    rw [(h_loc_14439 ⟨eventually_eq_of_equal_invariants, by omega⟩ k).2, inv_inv]
    exact hC _
  have h_loc_19714 := valuation_cover_of_height_bound hL a (a + n + 1 + fr.length) ζ complex_span_of_rational_vectors (by omega) h_loc_14894 h_loc_7670
  obtain ⟨group_bound_of_absolute_bound, h_arg_4737, h_arg_11965, h_arg_6619⟩ := exists_list_of_boolean_tests
    (fun (c : Sea_100 × Sea_100) (ch : List ℕ) =>
      c.1.search_accepts_1 a && c.2.search_test a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => search_polynomial (c.1.fg_adjoin_and_is_transcendence_basis c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (search_polynomial (c.1.fg_adjoin_and_is_transcendence_basis c.2)) = 0) complex_span_of_rational_vectors.sections h_loc_19714
  have h_mem_1728 : ∀ q ∈ height_data.height_search_procedures (bounded_projection_weight, fr, List.ofFn CC, group_bound_of_absolute_bound, []),
      search_polynomial q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (search_polynomial q) = 0 := by
    intro q hq
    simp only [height_data.height_search_procedures, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨h_arg_9526, ⟨j, rfl⟩, h_ne_zero_254⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := h_arg_273 j q h_ne_zero_254
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := double_block_index_le (G := G) j.2 (hG j)
      rw [h_loc_23384]
      omega
    · exact h_arg_6619 c hc
  obtain ⟨h_arg_11852, h_arg_11908, h_arg_14261⟩ := exists_list_forall_zip
    (fun (cert : Sea_100 × List Sea_100) q => cert.1.search_accepts_1 (a + n) &&
      ((cert.1.mul q).fg_adjoin_and_is_transcendence_basis
        (Sea_100.dot_singleton_coordinate cert.2 (height_data.equations (bounded_projection_weight, fr, [], [], []) (a + n)))).search_accepts)
    (height_data.height_search_procedures (bounded_projection_weight, fr, List.ofFn CC, group_bound_of_absolute_bound, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := h_mem_1728 q hq
      obtain ⟨cert, hc1, nor_101⟩ := supported_search_polynomial hL (a + n) ζ bounded_projection_weight fr hD' hp' h_loc_8592 h_le_415 h_loc_15001 h_loc_19213
        q h1 h2
      exact ⟨cert, by simp [hc1, nor_101]⟩
  refine ⟨(bounded_projection_weight, fr, List.ofFn CC, group_bound_of_absolute_bound, h_arg_11852), h_loc_17032, ?_⟩
  simp only [height_data.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨h_arg_13344, ?_⟩, ?_⟩, h_arg_4737⟩, h_arg_11965⟩, h_arg_11908⟩, h_arg_14261⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, search_test_of_indices hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [Sea_100.search_accepts_1, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨search_test_of_indices hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (height_bounded_search hL (D (κ d))).search_accepts = true := by
      rw [search_accepts_iff_val_eq_zero hL, search_polynomial_encode]
      intro h0
      exact h_ne_zero_305 _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact h_arg_502 j


end w_arith.V.SchemeSetting_1
