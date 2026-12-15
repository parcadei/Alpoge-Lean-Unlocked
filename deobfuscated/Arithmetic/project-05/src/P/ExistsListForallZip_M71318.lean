module

public import P.ExistsLocalIntegralOfValuationMem_M33330

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1.ValuedSpecialization

open MvPolynomial Encodable w_arith.V.EffectiveForm_1

section h_arg_8880

lemma rename_fin_val_mem_supported {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma exists_list_forall_zip {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ distinguished_filtration : List β, distinguished_filtration.length = l.length ∧ (distinguished_filtration.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨distinguished_filtration, hlen, szp_100⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: distinguished_filtration, by simp [hlen], by simp [hy, szp_100]⟩

variable (hL : bombieri_lang_height_bound_2)
include hL

lemma search_polynomial_dot_1 (p q : List Sea_100) :
    search_polynomial (Sea_100.dot_singleton_coordinate p q) = (List.zipWith (fun r s => search_polynomial r * search_polynomial s) p q).sum := by
  induction p generalizing q with
  | nil => simp [Sea_100.dot_singleton_coordinate, Sea_100.val]
  | cons r p ih =>
    cases q with
    | nil => simp [Sea_100.dot_singleton_coordinate, Sea_100.val]
    | cons s q =>
      have := ih q
      simp only [Sea_100.dot_singleton_coordinate] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, search_polynomial_append hL, search_polynomial_mul hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma search_polynomial_dot {m : ℕ} (c d : Fin m → Sea_100) :
    search_polynomial (Sea_100.dot_singleton_coordinate (List.ofFn c) (List.ofFn d)) = ∑ i, search_polynomial (c i) * search_polynomial (d i) := by
  rw [search_polynomial_dot_1 hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma search_polynomial_eq_sum_mul {m : ℕ} (c : Fin m → Sea_100) (q : List Sea_100) (hq : q.length = m) :
    search_polynomial (Sea_100.dot_singleton_coordinate (List.ofFn c) q) =
      ∑ i : Fin m, search_polynomial (c i) * search_polynomial (q[(i : ℕ)]'(by omega)) := by
  rw [search_polynomial_dot_1 hL]
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    cases q with
    | nil => simp at hq
    | cons s q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hq
      rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => c i.succ) q hq]
      rfl

lemma supported_search_polynomial {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : Sea_100)
    (fr : List (Sea_100 × Sea_100))
    (hD : ∀ d : Fin fr.length, search_polynomial fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, search_polynomial fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (h_loc_8592 : ∀ d : Fin fr.length, aeval ζ (search_polynomial fr[d].1) ≠ 0) (h_ne_zero_699 : aeval ζ (search_polynomial W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (search_polynomial fr[d].1) * ζ (N + 1 + d) = aeval ζ (search_polynomial fr[d].2))
    (exists_det_difference_representation : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → search_polynomial W ∣ f)
    (q : Sea_100) (hq : search_polynomial q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (tan_101 : aeval ζ (search_polynomial q) = 0) :
    ∃ cert : Sea_100 × List Sea_100, cert.1.search_accepts_1 N = true ∧
      ((cert.1.mul q).fg_adjoin_and_is_transcendence_basis (Sea_100.dot_singleton_coordinate cert.2
        (height_data.equations (W, fr, [], [], []) N))).search_accepts = true := by
  classical
  obtain ⟨E, hE, h_arg_649, hmem⟩ := witt_coordinate_reduction N fr.length ζ (search_polynomial W)
    (fun d => search_polynomial fr[d].1) (fun d => search_polynomial fr[d].2) hD hp h_loc_8592 h_ne_zero_699 hζ exists_det_difference_representation _ hq tan_101
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨coordinate_matrix_linear_map_2, h_loc_3535, h_arg_7254⟩ := exists_passing_search_procedure hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => exists_finset_encoder_decoder hL (c i)
  refine ⟨(coordinate_matrix_linear_map_2, List.ofFn rc), ?_, ?_⟩
  · simp only [Sea_100.search_accepts_1, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_arg_7254, ?_⟩
    have : ¬ coordinate_matrix_linear_map_2.search_accepts = true := by
      rw [search_accepts_iff_val_eq_zero hL, h_loc_3535]
      rintro rfl
      simp at h_arg_649
    simpa using this
  · rw [search_accepts_iff_val_eq_zero hL, search_polynomial_sub hL, search_polynomial_mul hL, sub_eq_zero, h_loc_3535, ← hc]
    rw [search_polynomial_eq_sum_mul hL rc _ (by simp [height_data.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [height_data.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (height_data.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [height_data.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).fg_adjoin_and_is_transcendence_basis fr[d].2 := by
        simp [height_data.equations]
      have hX : search_polynomial [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [Sea_100.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, search_polynomial_sub hL, search_polynomial_mul hL, hX]

lemma valuation_cover_of_inverse_coordinates {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (h_lt_297 : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : Sea_100, e.search_accepts_1 a = true ∧ P.search_test a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      search_polynomial (e.fg_adjoin_and_is_transcendence_basis P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (search_polynomial (e.fg_adjoin_and_is_transcendence_basis P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, has_independent_restrictions⟩ := derivative_bound_or_of_plane_presentations (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have h_lt_1335 : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, twisted_real_part_cosine_bound, h_arg_14291⟩ := exists_passing_search_procedure hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨h_loc_4849, h_loc_13194, h_arg_4509⟩ := exists_finset_encoder_decoder hL (rename ι g)
  have h_loc_5474 : aeval ζ (search_polynomial re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [twisted_real_part_cosine_bound, aeval_rename]
    rfl
  have h_loc_5079 : aeval ζ (search_polynomial h_loc_4849) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [h_loc_13194, aeval_rename, hι, has_independent_restrictions]
  have hlo_136 : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
    have := Ideal.mem_map_of_mem (rename ι : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ) hg
    rw [Ideal.map_span] at this
    convert this using 2
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, rename_X]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨re, h_loc_4849, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Sea_100.search_accepts_1, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_arg_14291, ?_⟩
    have : ¬ re.search_accepts = true := by
      rw [search_accepts_iff_val_eq_zero hL]
      intro h0
      rw [h0, map_zero] at h_loc_5474
      exact he₀ h_loc_5474.symm
    simpa using this
  · simp only [Sea_100.search_test, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine h_lt_1335 i ((mem_vars_iff_mem_support i).2 ⟨_, h_arg_4509 m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 hlo_136) _ (h_arg_4509 m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [search_polynomial_sub hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [twisted_real_part_cosine_bound]
      exact supported_mono (Set.Iio_subset_Iio h_lt_297) (rename_fin_val_mem_supported e₀)
    · rw [h_loc_13194, mem_supported]
      intro i hi
      rcases h_lt_1335 i hi with h | h
      · exact lt_of_lt_of_le h h_lt_297
      · exact (hch i h).2
  · rw [search_polynomial_sub hL, map_sub, h_loc_5474, h_loc_5079, sub_self]

end h_arg_8880

end w_arith.V.SchemeSetting_1.ValuedSpecialization
