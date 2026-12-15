import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.diagonal_valuation_formula

open Module IntermediateFieldIndependence_2
open scoped NNReal Matrix

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem sup_append {α : Type} {r s : ℕ} (φ : α → ℝ≥0) (f : Fin r → α) (g : Fin s → α) :
    (Finset.univ.sup fun i => φ (Fin.append f g i)) =
      max (Finset.univ.sup fun i => φ (f i)) (Finset.univ.sup fun j => φ (g j)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact le_max_of_le_left (Finset.le_sup (f := fun i => φ (f i)) (Finset.mem_univ j))
    | right j =>
      rw [Fin.append_right]
      exact le_max_of_le_right (Finset.le_sup (f := fun j => φ (g j)) (Finset.mem_univ j))
  · refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun j _ => ?_)
    · have h := Finset.le_sup (f := fun i => φ (Fin.append f g i))
        (Finset.mem_univ (Fin.castAdd s j))
      rwa [Fin.append_left] at h
    · have h := Finset.le_sup (f := fun i => φ (Fin.append f g i))
        (Finset.mem_univ (Fin.natAdd r j))
      rwa [Fin.append_right] at h

theorem sup_fin_eq_max_last {n : ℕ} (φ : Fin (n + 1) → ℝ≥0) :
    Finset.univ.sup φ = max (Finset.univ.sup fun i => φ (Fin.castSucc i)) (φ (Fin.last n)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j =>
      exact le_max_of_le_left (Finset.le_sup (f := fun i => φ (Fin.castSucc i)) (Finset.mem_univ j))
  · exact max_le (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.le_sup (Finset.mem_univ _))

theorem sum_append_smul {r s : ℕ} (a : Fin r → Ω) (a' : Fin s → Ω) (e : Fin r → V) (e' : Fin s → V) :
    ∑ i, Fin.append a a' i • Fin.append e e' i = ∑ i, a i • e i + ∑ j, a' j • e' j := by
  rw [Fin.sum_univ_add]
  simp

theorem valued_family_of_append_left {r s : ℕ} {e : Fin r → V} {e' : Fin s → V}
    (h : valued_family_condition b ν (Fin.append e e')) :
    valued_family_condition b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [sum_append_smul, sup_append] at h1
  simpa using h1

theorem valued_family_comp {r n : ℕ} {e : Fin r → V} (h : valued_family_condition b ν e) {σ : Fin n → Fin r}
    (hσ : Function.Injective σ) : valued_family_condition b ν (e ∘ σ) := by
  classical
  intro a
  set A : Fin r → Ω := Function.extend σ a 0 with hA
  have hA1 : ∀ k, A (σ k) = a k := fun k => hσ.extend_apply a 0 k
  have h_ne_zero_861 : ∀ j, j ∉ Finset.univ.image σ → A j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  have hs : ∑ j, A j • e j = ∑ k, a k • (e ∘ σ) k := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))
        fun j _ hj => by rw [h_ne_zero_861 j hj, zero_smul],
      Finset.sum_image fun x _ y _ hxy => hσ hxy]
    simp [hA1]
  rw [← hs, h]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : j ∈ Finset.univ.image σ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
      rw [hA1]
      exact Finset.le_sup (f := fun k => b (a k)) (Finset.mem_univ k)
    · rw [h_ne_zero_861 j hj, map_zero]
      exact zero_le
  · refine Finset.sup_le fun k _ => ?_
    rw [← hA1]
    exact Finset.le_sup (f := fun j => b (A j)) (Finset.mem_univ _)

theorem exists_lower_triangular_matrix (padic_value_prime_zpow : ValuedSubspaceAxioms Ω V V b) {W : Submodule Ω V} (hW : PeriodPairCorrespondence b ν W) :
    ∀ (n : ℕ) (ε : Fin n → V), LinearIndependent Ω ε → Submodule.span Ω (Set.range ε) ≤ W →
      ∃ M : Matrix (Fin n) (Fin n) Ω, (∀ i j, i < j → M i j = 0) ∧
        valued_family_condition b ν fun i => ∑ j, M i j • ε j
  | 0, ε, _, _ => by
    obtain ⟨r, e, -, he⟩ := hW
    refine ⟨0, fun i => i.elim0, fun a => ?_⟩
    simpa using he.map_zero_1
  | n + 1, ε, hi, hs => by
    obtain ⟨r₁, s₁, e₁, e₁', h₁, -, he₁⟩ := padic_value_prime_zpow.sub ν W _ hW hs
    have hL : PeriodPairCorrespondence b ν (Submodule.span Ω (Set.range ε)) := ⟨r₁, e₁, h₁, valued_family_of_append_left he₁⟩
    have hsub : Set.range (Fin.init ε) ⊆ Set.range ε := Set.range_subset_iff.2 fun i => ⟨_, rfl⟩
    have hi' : LinearIndependent Ω (Fin.init ε) := hi.comp _ (Fin.castSucc_injective n)
    obtain ⟨M, hM, hF⟩ := exists_lower_triangular_matrix padic_value_prime_zpow hW n (Fin.init ε) hi' ((Submodule.span_mono hsub).trans hs)
    obtain ⟨r, s, e, e', h, h', he⟩ := padic_value_prime_zpow.sub ν _ _ hL (Submodule.span_mono hsub)
    have hr : r = n := by
      have h2 := PeriodPairCorrespondence.linear_independent_smul_generator (valued_family_of_append_left he) h
      rw [finrank_span_eq_card hi', Fintype.card_fin] at h2
      exact h2.symm
    have hrs : r + s = n + 1 := by
      have h2 := PeriodPairCorrespondence.linear_independent_smul_generator he h'
      rw [finrank_span_eq_card hi, Fintype.card_fin] at h2
      exact h2.symm
    obtain rfl : s = 1 := by omega
    subst hr
    have hmem : Fin.append e e' (Fin.natAdd r 0) ∈ Submodule.span Ω (Set.range ε) :=
      h' ▸ Submodule.subset_span ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    rw [Fin.append_right] at hc
    refine ⟨Matrix.of fun i j =>
        Fin.lastCases (c j) (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i,
      fun i j hij => ?_, fun a => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j' => simpa using hM i' j' (Fin.castSucc_lt_castSucc_iff.1 hij)
    have height_bihomogeneous_le : ∀ i', ∑ j, (Matrix.of fun i j => Fin.lastCases (c j)
        (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω)
          (Fin.castSucc i') j • ε j = ∑ j', M i' j' • Fin.init ε j' := fun i' => by
      simp [Fin.sum_univ_castSucc, Fin.init]
    have hlast : ∑ j, (Matrix.of fun i j => Fin.lastCases (c j)
        (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω)
          (Fin.last r) j • ε j = e' 0 := by
      simpa using hc
    rw [Fin.sum_univ_castSucc]
    simp only [height_bihomogeneous_le, hlast]
    set v := ∑ i', a (Fin.castSucc i') • ∑ j', M i' j' • Fin.init ε j' with wed_100
    have hvm : v ∈ Submodule.span Ω (Set.range e) := by
      rw [h]
      exact Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j' _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩))
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hvm
    have key := he (Fin.append c' fun _ => a (Fin.last r))
    rw [sum_append_smul, sup_append, hc'] at key
    have hv1 : ν v = Finset.univ.sup fun i => b (c' i) := by
      rw [← hc']
      exact valued_family_of_append_left he c'
    have polynomial_span_condition_holds : ν v = Finset.univ.sup fun i' => b (a (Fin.castSucc i')) := hF _
    rw [sup_fin_eq_max_last (fun i => b (a i)), ← polynomial_span_condition_holds, hv1]
    simpa using key

end Local


section Coord

variable {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : (Fin r → Ω) → ℝ≥0}

theorem matrix_mul_eq_sum_smul (M ε : Matrix (Fin r) (Fin r) Ω) :
    (M * ε : Fin r → Fin r → Ω) = fun i => ∑ j, M i j • ε j := by
  funext i k
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem diagonal_ne_zero_of_valued_family {M ε : Matrix (Fin r) (Fin r) Ω} (hM : ∀ i j, i < j → M i j = 0)
    (h_loc_1051 : valued_family_condition b ν (M * ε)) (i : Fin r) : M i i ≠ 0 := by
  have hu : IsUnit (M * ε) := Matrix.linearIndependent_rows_iff_isUnit.1 h_loc_1051.integral_extension_map
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular M fun k l exists_compatible_local_transform => hM k l exists_compatible_local_transform] at hd
  exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hd) i (Finset.mem_univ i)

theorem sum_eq_sum_cast_le_of_tail_zero {V : Type} [AddCommMonoid V] {n : ℕ} (h : n ≤ r) (g : Fin r → V)
    (hg : ∀ j : Fin r, n ≤ (j : ℕ) → g j = 0) : ∑ j, g j = ∑ l : Fin n, g (Fin.castLE h l) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := Fin.castLE h)
    fun x _ y _ hxy => Fin.castLE_injective h hxy]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
  by_contra hlt
  exact hj (Finset.mem_image.2 ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem valued_triangular_matrix_bound (padic_value_prime_zpow : ValuedSubspaceAxioms Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (h_loc_1051 : valued_family_condition b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    {n : ℕ} (h : n ≤ r) : compact_chart_density_gluing Ω ν (fun k : Fin n => ε (Fin.castLE h k)) =
      (∏ k : Fin n, b (M (Fin.castLE h k) (Fin.castLE h k)))⁻¹ := by
  set FiniteEvaluationScheme : Matrix (Fin n) (Fin n) Ω := Matrix.of fun k l => M (Fin.castLE h k) (Fin.castLE h l)
  have dif_105 : FiniteEvaluationScheme.det = ∏ k, M (Fin.castLE h k) (Fin.castLE h k) :=
    Matrix.det_of_isLowerTriangular FiniteEvaluationScheme fun k l exists_compatible_local_transform => hM _ _ ((Fin.castLE_lt_castLE_iff h).2 exists_compatible_local_transform)
  have h_loc_2247 : FiniteEvaluationScheme.det ≠ 0 := dif_105 ▸ Finset.prod_ne_zero_iff.2 fun k _ => hd _
  have hF : valued_family_condition b ν fun k : Fin n => ∑ j, M (Fin.castLE h k) j • ε j :=
    valued_family_comp h_loc_1051 (σ := Fin.castLE h) (Fin.castLE_injective h)
  have height_bihomogeneous_le : ∀ k, ∑ j, M (Fin.castLE h k) j • ε j = ∑ l, FiniteEvaluationScheme k l • ε (Fin.castLE h l) := fun k => by
    rw [sum_eq_sum_cast_le_of_tail_zero h]
    · rfl
    · intro j hj
      rw [hM _ _ (show Fin.castLE h k < j from Fin.lt_def.2 (by simp; omega)), zero_smul]
  have hpre : (fun k : Fin n => ε (Fin.castLE h k)) =
      fun k => ∑ l, FiniteEvaluationScheme⁻¹ k l • ∑ j, M (Fin.castLE h l) j • ε j := by
    funext k
    simp_rw [height_bihomogeneous_le, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_loc_2247),
      Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp
  rw [hpre, padic_value_prime_zpow.log_derivative_eq_derivative_mul_inv_prod ν n _ FiniteEvaluationScheme⁻¹ hF, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, dif_105,
    map_prod]

theorem triangular_matrix_bound (padic_value_prime_zpow : ValuedSubspaceAxioms Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (h_loc_1051 : valued_family_condition b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    {n : ℕ} (h : n ≤ r) : eta_100 (compact_chart_density_gluing Ω ν (fun k : Fin n => ε (Fin.castLE h k))) =
      ∑ k : Fin n, -eta_100 (b (M (Fin.castLE h k) (Fin.castLE h k))) := by
  rw [valued_triangular_matrix_bound padic_value_prime_zpow hM h_loc_1051 hd h, val_102, log_prod_1 _ _ fun k _ => (Valuation.ne_zero_iff b).2 (hd _),
    Finset.sum_neg_distrib]

theorem eventually_bounded_matrix_ratio (padic_value_prime_zpow : ValuedSubspaceAxioms Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (h_loc_1051 : valued_family_condition b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    (i : Fin r) : eta_100 (compact_chart_density_gluing Ω ν (fun k : Fin (i + 1) => ε (Fin.castLE i.2 k))) -
      eta_100 (compact_chart_density_gluing Ω ν (fun k : Fin i => ε (Fin.castLE i.2.le k))) = -eta_100 (b (M i i)) := by
  rw [triangular_matrix_bound padic_value_prime_zpow hM h_loc_1051 hd, triangular_matrix_bound padic_value_prime_zpow hM h_loc_1051 hd, Fin.sum_univ_castSucc]
  have e1 : ∀ k : Fin i, Fin.castLE i.2 (Fin.castSucc k) = Fin.castLE i.2.le k :=
    fun k => Fin.ext rfl
  have e2 : Fin.castLE i.2 (Fin.last i) = i := Fin.ext rfl
  simp only [e1, e2]
  ring

end Coord

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.diagonal_valuation_formula

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 diagonal_valuation_formula
open scoped NNReal Matrix

theorem valuation_basis_criterion : valued_extension_bound_2 := by
  intro k L Ω _ _ _ t h r ν hν ε hε
  have padic_value_prime_zpow : ∀ b : AbsoluteValueExtensionPoint L t, ValuedSubspaceAxioms Ω (Fin r → Ω) (Fin r → Ω) b.1 := fun b =>
    k.valuation_group_data.norm Ω (Fin r → Ω) (Fin r → Ω) b.1
  have dl := k.valuation_group_data.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have exi_136 := k.valuation_matrix_of_block_normal_form h
  have hli : LinearIndependent Ω ε := Matrix.linearIndependent_rows_of_det_ne_zero hε
  have hpre : ∀ n (hn : n ≤ r), LinearIndependent Ω fun k : Fin n => ε (Fin.castLE hn k) :=
    fun n hn =>
    hli.comp _ (Fin.castLE_injective hn)
  have hlo_136 : ∀ n (hn : n ≤ r), Submodule.span Ω (Set.range fun k : Fin n => ε (Fin.castLE hn k)) =
      Submodule.span Ω (ε '' {j | (j : ℕ) < n}) := fun n hn => by
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.castLE hn k, k.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have exists_weighted_homogeneous_monic_relation : ∀ n (hn : n ≤ r),
      Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) fun k : Fin n => ε (Fin.castLE hn k))) ∧
      weighted_subspace_height ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n})) =
        mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) fun k : Fin n => ε (Fin.castLE hn k)) :=
    fun n hn => by
    obtain ⟨h1, h2, -⟩ := dl.basis ν n _ (dl.sub ν ⊤ _ hν le_top) (hpre n hn)
    exact ⟨h1, hlo_136 n hn ▸ h2⟩
  have exists_square_parameter_configuration : ∀ i : Fin r, con_101 (Ω := Ω) ν ε i =
      weighted_subspace_height ν (Submodule.span Ω (ε '' {j | (j : ℕ) < i + 1})) -
        weighted_subspace_height ν (Submodule.span Ω (ε '' {j | (j : ℕ) < i})) := by
    intro i
    have e1 : {j | j ≤ i} = {j : Fin r | (j : ℕ) < i + 1} := by
      ext j
      exact Fin.le_def.trans Nat.lt_succ_iff.symm
    have e2 : {j | j < i} = {j : Fin r | (j : ℕ) < i} := by
      ext j
      exact Fin.lt_def
    simp only [con_101, e1, e2]
  refine ⟨⟨fun b => (exists_lower_triangular_matrix (padic_value_prime_zpow b) (hν.1 b) r ε hli le_top).choose, fun b => ?_⟩, ?_, ?_⟩
  · obtain ⟨hm, hon⟩ := (exists_lower_triangular_matrix (padic_value_prime_zpow b) (hν.1 b) r ε hli le_top).choose_spec
    exact ⟨hm, (matrix_mul_eq_sum_smul _ ε) ▸ hon⟩
  · rw [Finset.sum_congr rfl fun i _ => exists_square_parameter_configuration i,
      Fin.sum_univ_eq_sum_range (fun n => weighted_subspace_height ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n + 1})) -
        weighted_subspace_height ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n}))) r,
      Finset.sum_range_sub (fun n => weighted_subspace_height ν (Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < n})))]
    have htop : Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < r}) = ⊤ := by
      rw [← hlo_136 r le_rfl]
      exact (hpre r le_rfl).span_eq_top_of_card_eq_finrank' (by simp)
    have hbot : weighted_subspace_height ν (Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < 0})) = 0 := by
      rw [(exists_weighted_homogeneous_monic_relation 0 (Nat.zero_le r)).2]
      have e : (fun b : AbsoluteValueExtensionPoint L t =>
          eta_100 (compact_chart_density_gluing Ω (ν b) fun k : Fin 0 => ε (Fin.castLE (Nat.zero_le r) k))) = 0 := by
        funext b
        simp [compact_chart_density_gluing, eta_100]
      rw [e]
      exact exi_136.valuation_extension_condition_77.exists_bounded_local_ideal_expansion
    rw [htop, hbot, sub_zero]
  · intro m hm i
    have h_loc_1051 : ∀ b : AbsoluteValueExtensionPoint L t, valued_family_condition b.1 (ν b) fun i => ∑ j, m b i j • ε j := fun b =>
      (matrix_mul_eq_sum_smul (m b) ε) ▸ (hm b).2
    have hd : ∀ (b : AbsoluteValueExtensionPoint L t) j, m b j j ≠ 0 := fun b => diagonal_ne_zero_of_valued_family (hm b).1 (hm b).2
    have hφ : (fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (m b i i))) = fun b =>
        eta_100 (compact_chart_density_gluing Ω (ν b) fun k : Fin (i + 1) => ε (Fin.castLE i.2 k)) -
          eta_100 (compact_chart_density_gluing Ω (ν b) fun k : Fin i => ε (Fin.castLE i.2.le k)) := by
      funext b
      exact (eventually_bounded_matrix_ratio (padic_value_prime_zpow b) (hm b).1 (h_loc_1051 b) (hd b) i).symm
    have h1 := exists_weighted_homogeneous_monic_relation (i + 1) i.2
    have h0 := exists_weighted_homogeneous_monic_relation i i.2.le
    refine ⟨fun b => hd b i, ?_, ?_⟩
    · rw [hφ]
      exact exi_136.map₂ (fun x y => x - y) _ _ (by simp) h1.1 h0.1
    · rw [hφ, exists_square_parameter_configuration, h1.2, h0.2]
      exact PositivePlaceFunctional.fg_adjoin_and_is_transcendence_basis exi_136.valuation_extension_condition_77 exi_136.both h1.1 h0.1

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
