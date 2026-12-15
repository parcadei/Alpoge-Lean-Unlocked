module

public import P.ExistsBihomogeneousCoordinates_M10828

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial Encodable w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1.ExtendedValuation_1

private lemma exists_siegel_combination_matrix (hL : bombieri_lang_height_bound_2) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : height_space)
    (hC : C.affine_chart_of_stalk_condition a (a + n) = true) (nonvanishing_on_closed_ball_of_frequently : ∀ q ∈ C.height_search_procedures, Sea_100.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : EtaleCoordinateChart y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.exists_finite_bihomogeneous_relations, A.x i = x' t) ∧
      (∀ i, Bounded_1 E (A.ρ i)) ∧ Bounded_1 (growth_function_bound E) A.inv := by
  classical
  obtain ⟨U, V, R, SubspaceDivisorData, T⟩ := C
  have h_loc_20222 := hC
  simp only [height_space.affine_chart_of_stalk_condition, height_space.exists_finite_bihomogeneous_relations, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at h_loc_20222
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, h_le_1259⟩, hT⟩, h_mem_1227⟩, h_loc_7275⟩, h_arg_13179⟩, h_le_1198⟩ := h_loc_20222
  have h_ne_zero_462 : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (h_mem_1227 t ht).2
  let ind : Fin n ⊕ Fin V.length → ℕ := Sum.elim (fun p => (p : ℕ)) (fun q => n + q)
  let e : Fin a ⊕ Fin n ⊕ Fin V.length → ℕ :=
    Sum.elim (fun i => (i : ℕ)) (fun t => (U ++ V).getD (ind t) 0)
  have hind : ∀ t, ind t < (U ++ V).length := by
    rintro (p | q)
    · simp only [ind, Sum.elim_inl, List.length_append]; have := p.isLt; omega
    · simp only [ind, Sum.elim_inr, List.length_append]; have := q.isLt; omega
  have hgen : ∀ t, e (.inr t) ∈ U ++ V := fun t => by
    simp only [e, Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (hind t)]
    exact List.getElem_mem _
  have he : Function.Injective e := by
    rintro (i | t) (i' | t') h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg _ (Fin.ext h)
    · exfalso
      have h1 := (h_mem_1227 _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (h_mem_1227 _ (hgen t)).1
      rw [h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i'.isLt
      omega
    · simp only [e, Sum.elim_inr] at h
      rw [List.getD_eq_getElem _ _ (hind t), List.getD_eq_getElem _ _ (hind t')] at h
      have h2 := (hnd.getElem_inj_iff).1 h
      congr 1
      rcases t with p | q <;> rcases t' with p' | q' <;>
        simp only [ind, Sum.elim_inl, Sum.elim_inr] at h2
      · exact congrArg _ (Fin.ext h2)
      · have := p.isLt; omega
      · have := p'.isLt; omega
      · exact congrArg _ (Fin.ext (by omega))
  have h_loc_21209 : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with analytic_bound_of_normalizer_reduction | analytic_bound_of_normalizer_reduction
      · exact ⟨.inr (.inl ⟨k, analytic_bound_of_normalizer_reduction⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have h_loc_4981 : ∀ p : Sea_100, p.search_test a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => h_loc_21209 i (search_test_iff.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have h_loc_15241 : encode V ≤ E :=
    (encode_fst_le (V, R, SubspaceDivisorData, T)).trans ((encode_snd_le (U, V, R, SubspaceDivisorData, T)).trans hE)
  have hRE : encode R ≤ E := (encode_fst_le (R, SubspaceDivisorData, T)).trans ((encode_snd_le (V, R, SubspaceDivisorData, T)).trans
    ((encode_snd_le (U, V, R, SubspaceDivisorData, T)).trans hE))
  have h_le_5816 : encode SubspaceDivisorData ≤ E := (encode_fst_le (SubspaceDivisorData, T)).trans ((encode_snd_le (R, SubspaceDivisorData, T)).trans
    ((encode_snd_le (V, R, SubspaceDivisorData, T)).trans ((encode_snd_le (U, V, R, SubspaceDivisorData, T)).trans hE)))
  have h_mem_1190 : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((SubspaceDivisorData.getD c []).getD l []).search_test a (U ++ V) = true ∧
      encode ((SubspaceDivisorData.getD c []).getD l []) ≤ E := by
    intro c l
    rcases get_default_mem_or_eq_default SubspaceDivisorData [] c with hc | hc
    · rcases get_default_mem_or_eq_default (SubspaceDivisorData.getD c []) [] l with hl | hl
      · exact ⟨h_arg_13179 _ hc _ hl, (encode_le_encode_list_of_mem hl).trans ((encode_le_encode_list_of_mem hc).trans h_le_5816)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    Sea_100.val (indexed_exponent_polynomial e) (R.getD r [])
  let ThetaOrbitSeparation : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => Sea_100.val (indexed_exponent_polynomial e) ((SubspaceDivisorData.getD c []).getD l [])
  have has_deriv_at_radial_eval : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : Sea_100), p.search_test a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (Sea_100.val (indexed_exponent_polynomial e) p)) =
        Sea_100.val x' (p.derivation_complexity_bound (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      rename_val_eq_val e p (h_loc_4981 p hp), derivation_val_eq_aeval_pderiv hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, h_ne_zero_462]
  have h_loc_2800 : (Matrix.of fun r l : Fin V.length =>
        Sea_100.val x' ((R.getD r []).derivation_complexity_bound ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => Sea_100.val x' ((SubspaceDivisorData.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < SubspaceDivisorData.length := by have := c.isLt; omega
    have hm : (Sea_100.dot_singleton_coordinate (V.map fun l => R[r].derivation_complexity_bound l) SubspaceDivisorData[c]).fg_adjoin_and_is_transcendence_basis
        (if (r : ℕ) = c then [(false, [])] else []) ∈ height_space.height_search_procedures (U, V, R, SubspaceDivisorData, T) := by
      simp only [height_space.height_search_procedures, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), get_elem_mem_zip_idx hr, (SubspaceDivisorData[c], c), get_elem_mem_zip_idx hc, rfl⟩)
    have h := nonvanishing_on_closed_ball_of_frequently _ hm
    rw [val_sub_1 hL, sub_eq_zero, val_dot_eq_sum hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : Sea_100.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [Sea_100.val]
      · have h_loc_3479 : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, h_loc_3479, val_nil]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].derivation_complexity_bound l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, ThetaOrbitSeparation.det, ?_, ?_, ?_, ?_⟩ : EtaleCoordinateChart y n),
    (length_le_encode V).trans h_loc_15241, fun i => ⟨_, hgen i, rfl⟩,
    fun r => bounded_val_of_encode_le e ((encode_le_encode_list_of_mem (h_mem_1190 r)).trans hRE), ?_⟩
  · intro t h0
    have := adjacent_coordinates_mul_eq_one (U, V, R, SubspaceDivisorData, T) nonvanishing_on_closed_ball_of_frequently (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (aeval_search_polynomial e _ (h_loc_4981 _ (h_loc_7275 _ (h_mem_1190 r))) x').trans
      (nonvanishing_on_closed_ball_of_frequently _ (by
        simp only [height_space.height_search_procedures, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (h_mem_1190 r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix ThetaOrbitSeparation =
        Matrix.of fun l c : Fin V.length => Sea_100.val x' ((SubspaceDivisorData.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ThetaOrbitSeparation]
      exact aeval_search_polynomial e _ (h_loc_4981 _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          Sea_100.val x' ((R.getD r []).derivation_complexity_bound ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact has_deriv_at_radial_eval _ _ (h_loc_7275 _ (h_mem_1190 r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, h_loc_2800, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := h_le_1198 _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        height_space.height_search_procedures (U, V, R, SubspaceDivisorData, T) := by
      simp only [height_space.height_search_procedures, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), get_elem_mem_zip_idx ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [Sea_100.val] using nonvanishing_on_closed_ball_of_frequently _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := h_loc_21209 j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have eva_108 : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := adjacent_coordinates_mul_eq_one (U, V, R, SubspaceDivisorData, T) nonvanishing_on_closed_ball_of_frequently h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff eva_108]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := factorial_growth_bound_1 ThetaOrbitSeparation (D := E) (B := E)
      (fun l c => (search_value_complexity_le e (hM c l).2).1)
      (fun l c => (search_value_complexity_le e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := growth_bound_spec ((length_le_encode V).trans h_loc_15241)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma height_bound_of_bombieri_lang (hL : bombieri_lang_height_bound_2) {a n : ℕ} (P : height_data) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : Sea_100.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ growth_function_bound (encode P), ∃ A : Fin J → EtaleCoordinateChart (fun i : Fin a => x i) n,
      etale_chart_family_condition A ∧ ∀ j, (A j).s ≤ growth_function_bound (encode P) ∧
        (∀ i, Quo_100 (growth_function_bound (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, Bounded_1 (growth_function_bound (encode P)) ((A j).ρ i)) ∧
        Bounded_1 (growth_function_bound (encode P)) (A j).inv := by
  classical
  have h_loc_20222 := hP
  simp only [height_data.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h_loc_20222
  obtain ⟨⟨⟨⟨⟨⟨h_le_4685, hD⟩, h_loc_15655⟩, hlen⟩, h_loc_16063⟩, h_arg_5073⟩, hQ⟩ := h_loc_20222
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => Sea_100.val x d.2 / Sea_100.val x d.1).getD 0
  have h_le_8179 : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have h_loc_14352 : ∀ d ∈ P.2.1, Sea_100.val x d.1 ≠ 0 := fun d hd =>
    specialization_bound_of_alg_size hL hx (indices_lt_of_search_test (search_rejection_iff.1 (hD d hd).1).1) (search_rejection_iff.1 (hD d hd).1).2
  have h_loc_24305 : ∀ p : Sea_100, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → Sea_100.val x' p = Sea_100.val x p :=
    fun p hp => val_congr_of_eq_on_support fun m hm i hi => h_le_8179 i (by have := hp m hm i hi; omega)
  have hei_109 : ∀ p : Sea_100, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, Sea_100.val x' q = 0 := by
    intro q hq
    simp only [height_data.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [h_loc_24305 _ (indices_lt_of_search_test h_le_4685)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = Sea_100.val x d.2 / Sea_100.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have wed_100 : Sea_100.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [Sea_100.val]
      rw [val_sub_1 hL, residue_congr_mul hL, wed_100, hxi, h_loc_24305 _ (indices_lt_of_search_test (hD d hdm).2),
        h_loc_24305 _ (hei_109 _ (indices_lt_of_search_test (search_rejection_iff.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (h_loc_14352 d hdm), sub_self]
  have nonvanishing_on_closed_ball_of_frequently : ∀ q ∈ P.height_search_procedures, Sea_100.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := exists_mem_zip_of_mem_right h_arg_5073 hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := val_eq_zero_of_accepts hL x' hz
    rw [val_sub_1 hL, residue_congr_mul hL, val_dot_eq_zero_of_right hL x' _ _ heq, sub_zero] at h1
    have eva_108 : Sea_100.val x' r.1 ≠ 0 := by
      rw [h_loc_24305 _ (hei_109 _ (indices_lt_of_search_test (search_rejection_iff.1 hs).1))]
      exact specialization_bound_of_alg_size hL hx (indices_lt_of_search_test (search_rejection_iff.1 hs).1) (search_rejection_iff.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left eva_108
  have h_mem_617 : ∀ C ∈ P.2.2.1, ∀ q ∈ C.height_search_procedures, Sea_100.val x' q = 0 := fun C hC q hq =>
    nonvanishing_on_closed_ball_of_frequently q (by
      simp only [height_data.height_search_procedures, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have h_mem_1482 : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => h_le_8179 i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have h_le_1044 : encode P.2.2.1 ≤ E :=
    (encode_fst_le _).trans ((encode_snd_le _).trans (encode_snd_le P))
  have h_le_5556 : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (encode_le_encode_list_of_mem hC).trans h_le_1044
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.exists_finite_bihomogeneous_relations, N < t := fun C hC t ht => by
    have h := h_loc_15655 C hC
    simp only [height_space.affine_chart_of_stalk_condition, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → Quo_100 E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => Sea_100.val x d.2 / Sea_100.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have h_loc_4519 : encode d ≤ E :=
        (encode_le_encode_list_of_mem hdm).trans ((encode_fst_le _).trans (encode_snd_le P))
      have hr : ∀ p : Sea_100, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := hei_109 _ (indices_lt_of_search_test (search_rejection_iff.1 (hD d hdm).1).1)
      have h2 := indices_lt_of_search_test (hD d hdm).2
      refine ⟨Sea_100.val (indexed_exponent_polynomial Fin.val) d.2, Sea_100.val (indexed_exponent_polynomial Fin.val) d.1,
        bounded_val_of_encode_le _ ((encode_snd_le d).trans h_loc_4519),
        bounded_val_of_encode_le _ ((encode_fst_le d).trans h_loc_4519), ?_, ?_⟩
      · rw [aeval_search_polynomial _ _ (hr _ h1) x]
        exact h_loc_14352 d hdm
      · rw [aeval_search_polynomial _ _ (hr _ h1) x, aeval_search_polynomial _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (h_loc_14352 d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : EtaleCoordinateChart (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).exists_finite_bihomogeneous_relations, A.x i = x' t) ∧ (∀ i, Bounded_1 E (A.ρ i)) ∧
      Bounded_1 (growth_function_bound E) A.inv := fun j =>
    exists_siegel_combination_matrix hL x' _ (fun i => h_le_8179 i (by have := i.isLt; omega)) _
      (h_loc_15655 _ (List.getElem_mem _)) (h_mem_617 _ (List.getElem_mem _)) h_mem_1482
      (h_le_5556 _ (List.getElem_mem _))
  choose A hAs hAx h_le_5217 h_loc_5046 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (h_le_1044.trans (le_growth_bound E)), A, ?_,
    fun j => ⟨(hAs j).trans (le_growth_bound E), fun i => ?_,
      fun i => effective_form_bound_mono (le_growth_bound E) (h_le_5217 j i), h_loc_5046 j⟩⟩
  · intro O hO
    by_contra hno
    have h_le_5983 : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have h_loc_9509 : ∀ l ∈ P.2.2.1.map (fun C => C.exists_finite_bihomogeneous_relations.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := h_le_5983 ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        adjacent_coordinates_mul_eq_one _ (h_mem_617 _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, h_loc_5640⟩ := exists_section_forall _ _ h_loc_9509
    obtain ⟨commuting_span_involution_bound, h_le_1258⟩ := exists_mem_zip_of_mem_right hlen hch
    obtain ⟨⟨aev_102, hus⟩, h_monic_17⟩ := h_loc_16063 _ h_le_1258
    have h_mem_1189 : commuting_span_involution_bound ∈ P.2.2.2.1 := (List.of_mem_zip h_le_1258).1
    have com_102 : Sea_100.val x' commuting_span_involution_bound.1 = Sea_100.val x' commuting_span_involution_bound.2 := by
      rw [← sub_eq_zero, ← val_sub_1 hL]
      exact nonvanishing_on_closed_ball_of_frequently _ (by
        simp only [height_data.height_search_procedures, List.mem_append, List.mem_map]
        exact Or.inr ⟨commuting_span_involution_bound, h_mem_1189, rfl⟩)
    have h_loc_18716 : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [h_le_8179 i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (Sea_100.val x' commuting_span_involution_bound.2) < 1 := by
      refine valuation_val_lt_one O x' commuting_span_involution_bound.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases search_test_iff.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (h_loc_18716 i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_loc_5640 i h
          exact (valuation_inverse_lt_one_of_not_mem O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := h_monic_17 m hm
        refine ⟨i, hi, ?_⟩
        rcases search_test_iff.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_loc_5640 i h
          exact valuation_inverse_lt_one_of_not_mem O hu1 hu2
    have h_mem_558 : ∀ m ∈ commuting_span_involution_bound.1, ∀ i ∈ m.2, i < a := indices_lt_of_search_test (search_rejection_iff.1 aev_102).1
    have hS : Sea_100.val x' commuting_span_involution_bound.1 ∈ gen (fun i : Fin a => x i) := aeval_aeval_mem_subring _ fun m hm i hi => by
      rw [h_le_8179 i (by have := h_mem_558 m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, h_mem_558 m hm i hi⟩, rfl⟩
    have eva_108 : Sea_100.val x' commuting_span_involution_bound.1 ≠ 0 := by
      have hN' : ∀ m ∈ commuting_span_involution_bound.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := h_mem_558 m hm i hi; omega
      rw [h_loc_24305 _ (hei_109 _ hN')]
      exact specialization_bound_of_alg_size hL hx hN' (search_rejection_iff.1 aev_102).2
    have hinv : O.valuation (Sea_100.val x' commuting_span_involution_bound.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (Sea_100.val x' commuting_span_involution_bound.1 * (Sea_100.val x' commuting_span_involution_bound.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (Sea_100.val x' commuting_span_involution_bound.1) * O.valuation (Sea_100.val x' commuting_span_involution_bound.1)⁻¹
          ≤ O.valuation (Sea_100.val x' commuting_span_involution_bound.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, com_102]; exact hlt
    rw [mul_inv_cancel₀ eva_108, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact quotient_size_mono_1 (le_growth_bound E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem number_field_valuation_comparison : bombieri_lang_exceptional_locus_condition_1 := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [check_height_data, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨height_bound_prod, szp_100⟩ := hc
  have h0 := val_eq_zero_of_accepts hL x height_bound_prod
  rw [val_sub_1 hL, hw, zero_sub, neg_eq_zero, val_fold_mul hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, blo_104, A, hA, h_loc_3229⟩ := height_bound_of_bombieri_lang hL P (szp_100 P hPc) x hx hP0 htop
  have hg : growth_function_bound (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, h_loc_15676⟩, hlift⟩ := hG
    have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (h_loc_15676 b))
    have exists_strip_exp_power : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (homogeneous_component_eq_self_1 _)
    have hP : encode P ≤ encode c := encode_le_encode_list_of_mem hPc
    refine le_trans ?_ ((exists_strip_exp_power 97).trans (hlift _))
    change growth_function_bound (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc growth_function_bound (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (h_loc_15676 _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := h_loc_15676 _
  intro g
  exact ⟨J, blo_104.trans hg, A, hA, fun j => ⟨(h_loc_3229 j).1.trans hg, fun i => quotient_size_mono_1 hg ((h_loc_3229 j).2.1 i),
    fun i => effective_form_bound_mono hg ((h_loc_3229 j).2.2.1 i), effective_form_bound_mono hg (h_loc_3229 j).2.2.2⟩⟩

end w_arith.V.SchemeSetting_1
