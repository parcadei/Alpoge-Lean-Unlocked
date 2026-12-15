module

public import P.ExistsListForallZip_M71318

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1.ValuedSpecialization

open MvPolynomial Encodable w_arith.V.EffectiveForm_1

section h_arg_5346

lemma aeval_eq_of_eq_on_support {K : Type} [CommRing K] {s : Set ℕ} (ξ ζ : ℕ → K)
    (h : ∀ t ∈ s, ξ t = ζ t) (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ s) :
    aeval ξ f = aeval ζ f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    simp [h t ht]
  | algebraMap z => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

def block_degree_bound (a n s b : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → ℕ :=
  Sum.elim (fun i => (i : ℕ)) (Sum.elim (fun u => b + 2 * (u : ℕ)) fun v => b + 2 * (n + (v : ℕ)))

lemma block_degree_bound_injective (a n s b : ℕ) (hb : a ≤ b) :
    Function.Injective (block_degree_bound a n s b) := by
  intro i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [block_degree_bound, Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · have := i.2; omega
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

lemma aeval_jacobian_inverse_entry {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (C : EtaleCoordinateChart y n) (r c : Fin C.s) :
    aeval (Sum.elim y C.x) (∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ r) *
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c)) =
      if r = c then 1 else 0 := by
  set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
  set φ := (aeval (Sum.elim y C.x) : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ →ₐ[ℤ] K)
  have hunit : φ C.inv * (φ.mapMatrix M).det = 1 := by
    have := C.unit
    rw [map_mul, AlgHom.map_det] at this
    exact this
  have key : (φ.mapMatrix M) * (φ.mapMatrix M).adjugate = (φ.mapMatrix M).det • 1 :=
    Matrix.mul_adjugate _
  have h := congrFun (congrFun key r) c
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [map_sum]
  simp only [map_mul]
  have hadj : ∀ l, φ (M.adjugate l c) = (φ.mapMatrix M).adjugate l c := fun l => by
    have := congrFun (congrFun (RingHom.map_adjugate φ.toRingHom M) l) c
    simpa using this
  simp only [hadj]
  calc ∑ l, φ (pderiv (Sum.inr (Sum.inr l)) (C.ρ r)) * (φ C.inv * (φ.mapMatrix M).adjugate l c)
      = φ C.inv * ∑ l, (φ.mapMatrix M) r l * (φ.mapMatrix M).adjugate l c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
        ring
    _ = if r = c then 1 else 0 := by
        rw [h, ← mul_assoc, hunit, one_mul]

def height_bounded_search (hL : bombieri_lang_height_bound_2) (f : MvPolynomial ℕ ℤ) : Sea_100 := (exists_finset_encoder_decoder hL f).choose

lemma search_polynomial_encode (hL : bombieri_lang_height_bound_2) (f : MvPolynomial ℕ ℤ) :
    search_polynomial (height_bounded_search hL f) = f :=
  (exists_finset_encoder_decoder hL f).choose_spec.1

def matrix_height_coordinate (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K} (b : ℕ)
    (C : EtaleCoordinateChart y n) (exi_200 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) ×
      (Fin n ⊕ Fin C.s)) : height_space :=
  (List.ofFn (fun u : Fin n => b + 2 * (u : ℕ)),
    List.ofFn (fun v : Fin C.s => b + 2 * (n + (v : ℕ))),
    List.ofFn (fun r => height_bounded_search hL (rename (block_degree_bound a n C.s b) (C.ρ r))),
    List.ofFn (fun c => List.ofFn fun l => height_bounded_search hL (rename (block_degree_bound a n C.s b)
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c))),
    List.ofFn (fun t => (block_degree_bound a n C.s b (Sum.inr (exi_200 t).1),
      block_degree_bound a n C.s b (Sum.inr (exi_200 t).2.1), block_degree_bound a n C.s b (Sum.inr (exi_200 t).2.2))))

lemma relation_indices_eq_map (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (C : EtaleCoordinateChart y n) (exi_200) :
    (matrix_height_coordinate hL b C exi_200).exists_finite_bihomogeneous_relations =
      (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp [matrix_height_coordinate, height_space.exists_finite_bihomogeneous_relations]

lemma search_test_of_indices (hL : bombieri_lang_height_bound_2) (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : (height_bounded_search hL f).search_test B L = true := by
  classical
  have hm := (exists_finset_encoder_decoder hL f).choose_spec.2
  simp only [Sea_100.search_test, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m h_loc_16964 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m h_loc_16964, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

lemma block_index_lt_or_mem (a n s b : ℕ) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    block_degree_bound a n s b v < a ∨ block_degree_bound a n s b v ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  rcases v with i | u | v
  · exact Or.inl i.2
  · exact Or.inr (List.mem_map.2 ⟨Fin.castAdd s u, List.mem_finRange _, by simp [block_degree_bound]⟩)
  · exact Or.inr (List.mem_map.2 ⟨Fin.natAdd n v, List.mem_finRange _, by simp [block_degree_bound]⟩)

lemma vars_rename_block_subset (a n s b : ℕ) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    ∀ i ∈ (rename (block_degree_bound a n s b) f).vars, i < a ∨ i ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact block_index_lt_or_mem a n s b v

lemma etale_chart_test_eq_true (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (hb : a + n < b) (C : EtaleCoordinateChart y n) (exi_200) :
    (matrix_height_coordinate hL b C exi_200).affine_chart_of_stalk_condition a (a + n) = true := by
  classical
  have hG := relation_indices_eq_map hL b C exi_200
  have hnd : ((List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ))).Nodup :=
    (List.nodup_finRange _).map fun k l h => Fin.ext (by simp at h; omega)
  simp only [height_space.affine_chart_of_stalk_condition, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hG,
    decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [matrix_height_coordinate]; omega
  · simp [matrix_height_coordinate]
  · simp [matrix_height_coordinate]
  · simp [matrix_height_coordinate]
  · intro i hi
    refine ⟨?_, List.count_eq_one_of_mem hnd hi⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    omega
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact search_test_of_indices hL _ a _ fun i hi => by
      rw [hG]; exact vars_rename_block_subset a n C.s b _ i hi
  · intro col hcol p hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hcol
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact search_test_of_indices hL _ a _ fun i hi => by
      rw [hG]; exact vars_rename_block_subset a n C.s b _ i hi
  · intro t ht
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ht
    have h : ∀ v : Fin n ⊕ Fin C.s, block_degree_bound a n C.s b (Sum.inr v) ∈
        (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
      intro v
      rcases block_index_lt_or_mem a n C.s b (Sum.inr v) with h | h
      · rcases v with u | v <;> simp [block_degree_bound] at h <;> omega
      · exact h
    exact ⟨⟨h _, h _⟩, h _⟩

lemma block_degree_bound_inr (a n s b : ℕ) (v : Fin n ⊕ Fin s) :
    block_degree_bound a n s b (Sum.inr v) = b + 2 * (finSumFinEquiv v : ℕ) := by
  rcases v with u | v <;> simp [block_degree_bound]

lemma block_index_lt (a n s b : ℕ) (hb : a ≤ b) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    block_degree_bound a n s b v < b + 2 * (n + s) := by
  rcases v with i | u | v
  · have := i.2; simp only [block_degree_bound, Sum.elim_inl]; omega
  · have := u.2; simp only [block_degree_bound, Sum.elim_inr, Sum.elim_inl]; omega
  · have := v.2; simp only [block_degree_bound, Sum.elim_inr]; omega

lemma rename_block_mem_supported (a n s b : ℕ) (hb : a ≤ b)
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    rename (block_degree_bound a n s b) f ∈ supported ℤ (Set.Iio (b + 2 * (n + s))) := by
  rw [mem_supported]
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact block_index_lt a n s b hb v

lemma etale_chart_eval_generators (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : EtaleCoordinateChart y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (block_degree_bound a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (block_degree_bound a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (exi_200 : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s))
    (h_loc_16003 : ∀ t, C.x (exi_200 t).2.1 * ζ t = C.x (exi_200 t).1 - C.x (exi_200 t).2.2) :
    ∀ q ∈ (matrix_height_coordinate hL b C exi_200).height_search_procedures,
      search_polynomial q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (search_polynomial q) = 0 := by
  classical
  have hab : a ≤ b := by omega
  have hι : ζ ∘ block_degree_bound a n C.s b = Sum.elim y C.x := by
    funext v
    rcases v with i | v
    · exact hy i
    · exact hgen v
  have h_loc_25116 : ∀ f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval ζ (rename (block_degree_bound a n C.s b) f) = aeval (Sum.elim y C.x) f := fun f => by
    rw [aeval_rename, hι]
  intro q hq
  simp only [height_space.height_search_procedures, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | hq) | ⟨⟨r, real_imag_entry_realizations⟩, hr, ⟨⟨c, ci⟩, hc, rfl⟩⟩) | ⟨⟨t, inu_100⟩, ht, rfl⟩
  · rw [relation_indices_eq_map] at hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    set v := finSumFinEquiv.symm k
    have hk : (k : ℕ) = (finSumFinEquiv v : ℕ) := by simp [v]
    have h1 := hgen v
    have h2 := hinv v
    rw [block_degree_bound_inr, ← hk] at h1 h2
    have hq : search_polynomial [(false, [b + 2 * (k : ℕ), b + 2 * (k : ℕ) + 1]), (true, [])] =
        X (b + 2 * (k : ℕ)) * X (b + 2 * (k : ℕ) + 1) - 1 := by
      simp [Sea_100.val, sub_eq_add_neg]
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_mem_supported.2 ?_)
      (X_mem_supported.2 ?_)) (Subalgebra.one_mem _), ?_⟩
    · have := k.2; simp only [Set.mem_Iio]; omega
    · have := k.2; simp only [Set.mem_Iio]; omega
    · simp only [map_sub, map_mul, aeval_X, map_one, h1, h2]
      rw [mul_inv_cancel₀ (C.ne v), sub_self]
  · simp only [matrix_height_coordinate, List.mem_ofFn] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [search_polynomial_encode]
    exact ⟨rename_block_mem_supported a n C.s b hab _, by rw [h_loc_25116]; exact C.root r⟩
  · obtain ⟨-, hri, hrx⟩ := List.mem_zipIdx hr
    obtain ⟨-, hci, hcx⟩ := List.mem_zipIdx hc
    simp only [matrix_height_coordinate, List.length_ofFn, zero_add] at hri hci
    simp only [matrix_height_coordinate, Nat.sub_zero, List.getElem_ofFn] at hrx hcx
    set R : Fin C.s := ⟨real_imag_entry_realizations, hri⟩
    set has_scaled_derivative_denominators : Fin C.s := ⟨ci, hci⟩
    set ι := block_degree_bound a n C.s b
    set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
    set S : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ :=
      ∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ R) * (C.inv * M.adjugate l has_scaled_derivative_denominators)
    have hδ : search_polynomial (if real_imag_entry_realizations = ci then [(false, [])] else []) = if R = has_scaled_derivative_denominators then 1 else 0 := by
      by_cases h : real_imag_entry_realizations = ci
      · have : R = has_scaled_derivative_denominators := Fin.ext h
        simp [h, this, Sea_100.val]
      · have : R ≠ has_scaled_derivative_denominators := fun e => h (congrArg Fin.val e)
        simp [h, this, Sea_100.val]
    have hq : search_polynomial ((Sea_100.dot_singleton_coordinate ((matrix_height_coordinate hL b C exi_200).2.1.map fun l => r.derivation_complexity_bound l) c).fg_adjoin_and_is_transcendence_basis
        (if real_imag_entry_realizations = ci then [(false, [])] else [])) = rename ι S - if R = has_scaled_derivative_denominators then 1 else 0 := by
      rw [search_polynomial_sub hL, hδ, hrx, hcx]
      simp only [matrix_height_coordinate, List.map_ofFn]
      rw [search_polynomial_dot hL]
      simp only [S, map_sum, map_mul]
      refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => ?_)
      simp only [Function.comp_apply, search_polynomial_deriv hL, search_polynomial_encode]
      rw [← pderiv_rename (block_degree_bound_injective a n C.s b hab)]
      rfl
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (rename_block_mem_supported a n C.s b hab S) ?_, ?_⟩
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · rw [map_sub, h_loc_25116, aeval_jacobian_inverse_entry C R has_scaled_derivative_denominators]
      split_ifs <;> simp
  · obtain ⟨-, hti, hx⟩ := List.mem_zipIdx ht
    simp only [matrix_height_coordinate, List.length_ofFn, zero_add] at hti
    simp only [matrix_height_coordinate, Nat.sub_zero, List.getElem_ofFn] at hx
    rw [hx]
    dsimp only
    set T : Fin (a + n + 1) := ⟨inu_100, hti⟩
    set ι := block_degree_bound a n C.s b
    have hq : search_polynomial [(false, [ι (Sum.inr (exi_200 T).2.1), inu_100]), (true, [ι (Sum.inr (exi_200 T).1)]),
        (false, [ι (Sum.inr (exi_200 T).2.2)])] = X (ι (Sum.inr (exi_200 T).2.1)) * X inu_100 -
          X (ι (Sum.inr (exi_200 T).1)) + X (ι (Sum.inr (exi_200 T).2.2)) := by
      simp [Sea_100.val]
      ring
    rw [hq]
    have hlt : ∀ v, ι v ∈ Set.Iio (b + 2 * (n + C.s)) := fun v => block_index_lt a n C.s b hab v
    refine ⟨Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.2 (hlt _)) (X_mem_supported.2 ?_)) (X_mem_supported.2 (hlt _)))
      (X_mem_supported.2 (hlt _)), ?_⟩
    · simp only [Set.mem_Iio]; omega
    · have h := h_loc_16003 T
      simp only [map_add, map_sub, map_mul, aeval_X, hgen, ι]
      have : ζ inu_100 = ζ (T : ℕ) := rfl
      rw [this, h]
      ring

lemma etale_chart_eval_relations (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : EtaleCoordinateChart y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (block_degree_bound a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (block_degree_bound a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (h_loc_16003 : ∀ t : Fin (a + n + 1), ∃ i j k, C.x j * ζ t = C.x i - C.x k) :
    ∃ CC : height_space,
      CC.exists_finite_bihomogeneous_relations = (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) ∧
      CC.affine_chart_of_stalk_condition a (a + n) = true ∧ ∀ q ∈ CC.height_search_procedures,
        search_polynomial q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (search_polynomial q) = 0 := by
  choose i j k h_arg_6833 using h_loc_16003
  refine ⟨matrix_height_coordinate hL b C fun t => (i t, j t, k t), relation_indices_eq_map hL b C _,
    etale_chart_test_eq_true hL b hb C _, etale_chart_eval_generators hL a n b ζ y hy C hb hgen hinv _ h_arg_6833⟩

end h_arg_5346

end w_arith.V.SchemeSetting_1.ValuedSpecialization
