import P.DerivationEmbeddingInvariance_M77914
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem plucker_coordinates_smul {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    plucker_coordinates (fun a => c a • u a) = (∏ a, c a) • plucker_coordinates u := by
  funext I
  simp only [plucker_coordinates, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem plucker_coordinates_change_basis {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    plucker_coordinates (fun b => ∑ a, P a b • u a) = P.det • plucker_coordinates u := by
  funext I
  simp only [plucker_coordinates, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (subset_index_embedding n s I a)) =
      (Matrix.of fun a b => u b (subset_index_embedding n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem selected_row_minors_smul {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    selected_row_minors (fun r => m r • L r) J = (∏ a, m (J a)) • selected_row_minors L J :=
  plucker_coordinates_smul (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem exterior_coordinate_subspace_smul_1 {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    exterior_coordinate_subspace (fun r => m r • L r) om = exterior_coordinate_subspace L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext mem_domain_of_image_mem
  show (∀ J : Fin k → Fin R, selected_row_minors (fun r => m r • L r) J ⬝ᵥ om = 0 →
      selected_row_minors (fun r => m r • L r) J ⬝ᵥ mem_domain_of_image_mem = 0) ↔
    ∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ om = 0 → selected_row_minors L J ⬝ᵥ mem_domain_of_image_mem = 0
  simp only [selected_row_minors_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem exterior_coordinate_subspace_smul {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : exterior_coordinate_subspace L (c • om) = exterior_coordinate_subspace L om := by
  ext mem_domain_of_image_mem
  show (∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ (c • om) = 0 → selected_row_minors L J ⬝ᵥ mem_domain_of_image_mem = 0) ↔
    ∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ om = 0 → selected_row_minors L J ⬝ᵥ mem_domain_of_image_mem = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem exterior_subspace_of_independent {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : exterior_coordinate_subspace L (plucker_coordinates u) = Submodule.span K {plucker_coordinates u}) : linear_forms_subspace_condition L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have h_linIndep_29 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ h_linIndep_29 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : transform_section_component T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc transform_section_component T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have dif_105 : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, plucker_coordinates_change_basis, exterior_coordinate_subspace_smul L dif_105.ne_zero, hE,
    Submodule.span_singleton_smul_eq dif_105]

omit [NumberField K] in
theorem span_first_rows_eq (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (first_rows x k hk)) = exists_unimodular_of_eval_independent x k := by
  unfold exists_unimodular_of_eval_independent first_rows
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrank_initial_row_span {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (exists_unimodular_of_eval_independent x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← span_first_rows_eq x hk, finrank_span_eq_card (b := first_rows x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem exists_unimodular_transform (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : exists_unimodular_of_eval_independent x k ≤ exists_unimodular_of_eval_independent x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem row_span_zero (x : Fin n → Fin n → K) : exists_unimodular_of_eval_independent x 0 = ⊥ := by
  simp [exists_unimodular_of_eval_independent]

theorem row_span_eq_top {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : exists_unimodular_of_eval_independent x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [exists_unimodular_of_eval_independent, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem first_rows_mem_initial_span (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    first_rows x k hk a ∈ exists_unimodular_of_eval_independent x k := by
  rw [← span_first_rows_eq x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem plucker_span_eq {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (val_151 : 1 ≤ k)
    (hE : exterior_coordinate_subspace L (plucker_coordinates (first_rows x k hk.le)) =
      Submodule.span K {plucker_coordinates (first_rows x k hk.le)}) : linear_forms_subspace_condition L (exists_unimodular_of_eval_independent x k) := by
  have hfr := finrank_initial_row_span hli hk.le
  refine exterior_subspace_of_independent L hfr (first_rows_mem_initial_span x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem successive_parameter_bound {n com_109 : ℕ} (lam : Fin n → ℝ) (mul_map_div_of_fixed : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (h_le_1182 : 1 ≤ com_109) (h_le_7352 : com_109 ≤ n) (h_le_555 : ∀ h : com_109 - 1 < n, lam ⟨com_109 - 1,
        h⟩ ≤ 1)
    {q : ℝ} (tan_101 : 0 ≤ q)
    (hE : ∀ k (hk : k < n), com_109 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have exh_100 : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (h_le_555 (by omega))
      simpa using Real.log_nonpos (mul_map_div_of_fixed _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < com_109
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (h_le_555 (by omega))
        have h2 := Real.log_nonpos (mul_map_div_of_fixed _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) tan_101
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (mul_map_div_of_fixed _).ne' (mul_map_div_of_fixed _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have h_loc_10212 : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => exh_100 j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [h_loc_10212 n]
  rw [h2] at h1
  linarith

theorem parameter_bound_nonneg (c₃ h_loc_2858 h_arg_2838 h_arg_7516 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (h_arg_2838 : ℝ) + 1 + R * (n + h_arg_2838 + h_arg_7516) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((h_loc_2858 : ℝ) * ((h_arg_2838 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (h_arg_7516 + h_arg_2838 + 1) + (c₃ : ℝ) * ((h_arg_2838 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_loc_4634 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_loc_5131 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ h_loc_4634 (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ h_loc_2858 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ h_arg_2838 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ h_arg_7516 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_mem_588 : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have h_le_2281 : M = ((c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1 → a * ((h_arg_2838 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((h_arg_2838 : ℝ) + 1) ≤ ((c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have spe_100 : ((c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1) ≤ M := by
      rw [h_le_2281]
      exact le_mul_of_one_le_right (by positivity) h_mem_588
    linarith
  have first_period_eq : ((c₃ : ℝ) + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have h_le_1338 : (h_loc_2858 : ℝ) * ((h_arg_2838 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have h_lt_1269 : 0 ≤ M := le_trans (by positivity) first_period_eq
  have h_loc_16936 : (h_arg_2838 : ℝ) + 1 + R * (n + h_arg_2838 + h_arg_7516) ≤ M := by
    have e1 : 0 ≤ ((h_arg_2838 : ℝ) + 1) * ((h_arg_7516 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((h_arg_2838 : ℝ) + 1 + R * (n + h_arg_2838 + h_arg_7516)) := by
      ring_nf
      positivity
    have g1 : ((h_arg_7516 : ℝ) + 1) * ((h_arg_2838 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((h_arg_2838 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (h_arg_7516 : ℝ) + 1 ≤ (c₃ : ℝ) + h_loc_2858 + h_arg_7516 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have lift_compatibility_of_intertwining := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have h_loc_9582 : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg h_lt_1269 (by linarith)) h_loc_9582
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨h_lt_1269, h_loc_16936, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) h_lt_1269
    linarith
  · have e1 := mul_le_mul_of_nonneg_left h_le_1338
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have ist_101 : (n : ℝ) * (h_arg_7516 + h_arg_2838 + 1) + (c₃ : ℝ) * ((h_arg_2838 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + h_arg_7516 + 1) * ((h_arg_2838 : ℝ) + 1)) -
          ((n : ℝ) * (h_arg_7516 + h_arg_2838 + 1) + (c₃ : ℝ) * ((h_arg_2838 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have ite_101 := mul_le_mul_of_nonneg_left first_period_eq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have ite_102 : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have fou_104 := mul_le_mul_of_nonneg_right ite_102 h_lt_1269
    have mul_le_two_pow := mul_le_mul_of_nonneg_left (ist_101.trans (ite_101.trans fou_104))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end ExplicitBounds_1.EffectiveSubspace_1
