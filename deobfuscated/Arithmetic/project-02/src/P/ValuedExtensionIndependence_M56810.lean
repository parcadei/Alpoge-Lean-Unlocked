import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342
import P.ExistsKernelVectorOrBoundedMultiplier_M94757

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem valued_extension_independence : intermediate_valuation_restriction_2 := by
  intro exists_map_of_projective_relations _ h_loc_21451 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η hlo_136 hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_le_6587 : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← hlo_136]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have h_loc_3002 := invariant_spanning_basis_change.exists_kernel_vector_or_bounded_multiplier exists_map_of_projective_relations hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← hlo_136, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.monodromy_comparison_condition, ∃ (c : Ω) (y y' : Place_1 Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.adj_100 β) = algebraMap Ω F c ∧ ∀ a ∈ M.Pol_101 β, ((∃ a' ∈ M.Pol_101 β, ∃ a'' ∈ M.Pol_101 β,
        a = M.par β * a' + M.par (S.adj_100 β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := h_loc_21451 L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.exists_strip_exp_power β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' h_mem_2362 using hch
  let mu : S.monodromy_comparison_condition → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have h_loc_24863 : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [invariant_spanning_basis_change.place_val_linear_combination exists_map_of_projective_relations hB hM (hy β) _ a q hq, invariant_spanning_basis_change.place_val_linear_combination exists_map_of_projective_relations hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have h_loc_18818 : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using h_loc_24863 β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have h_mem_26 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := h_loc_24863 β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have h_mem_985 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := h_loc_24863 β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have h_le_2250 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ frame_valuation X 2 b.1 q :=
    fun β q hq => invariant_spanning_basis_change.effective_bound_of_prime_power_window exists_map_of_projective_relations hB hM h_loc_3002 hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, frame_valuation X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.Pol_101 β, ∃ a'' ∈ M.Pol_101 β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.adj_100 β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (h_mem_2362 β hβ).2.2.2 _ (invariant_spanning_basis_change.local_section_valuation_estimate exists_map_of_projective_relations hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have smo_100 : ∀ β ∈ P, ∃ m, (en m : S.monodromy_comparison_condition) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have hme_109 : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ frame_valuation X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, wed_100⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := invariant_spanning_basis_change.local_section_valuation_estimate exists_map_of_projective_relations hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have h_loc_19963 : ((en j : S.monodromy_comparison_condition) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [wed_100 (en j) (en j).2] at e1 e2
    simp only [h_loc_19963] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ h_mem_219 h_loc_12324 h_loc_2569 using hme_109
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ h_le_6587]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact h_loc_2569 i j
  have hlo_167 : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (invariant_spanning_basis_change.valuation_one_matrix_entry_le_one b.1 i j))
  have dif_105 := invariant_spanning_basis_change.valuation_det_eq_one b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at dif_105; exact zero_ne_one dif_105
  have hinv := invariant_spanning_basis_change.inv_entry_le_one b.1 G hlo_167 dif_105
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have h_loc_3017 : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_mem_219 j)
  have h_loc_1323 : ∀ i, frame_valuation X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (invariant_spanning_basis_change.bound_of_disjoint_prime_supports b.1 h_loc_3002 _ _ fun j => Submodule.smul_mem _ _ (h_mem_219 j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [invariant_spanning_basis_change.smul_eq_cast_mul_vec b.1 h_loc_3002 _ (h_mem_219 j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (h_loc_12324 j)
  have h_loc_10415 : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [h_loc_24863 _ _ _ h_mem_219]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [h_mem_26 β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using h_loc_18818 β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [h_loc_18818 β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have h_le_3584 : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', lie_weight_generator, -, h_loc_1051⟩ :=
    (exists_map_of_projective_relations.valuation_group_data.norm Ω F F b.1).sub (frame_valuation X 2 b.1) (X.R 2 0) W' h_loc_3002 h_le_3584
  have he := invariant_spanning_basis_change.valued_family_append_left_1 b.1 h_loc_1051
  have h_le_6316 : ∀ l, e l ∈ W' := fun l => lie_weight_generator ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have h_loc_4606 : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using h_loc_3017 i
    | right l => simpa [h] using (h_le_6316 l).1
  have h_loc_18213 : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [h_loc_24863 _ _ _ h_loc_4606, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, h_loc_10415, (h_le_6316 _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have h_loc_14025 : valued_family_condition b.1 (frame_valuation X 2 b.1) h := by
    refine invariant_spanning_basis_change.valuation_bound_of_wronskian_ne_zero b.1 h_loc_3002 h h_loc_4606 (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using h_loc_1323 i
      | right l => simp [h, he.apply l]
    · have wed_100 : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_loc_4606 j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ frame_valuation X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := h_le_2250 (en m) _ wed_100
        rwa [h_loc_18213, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have hle_121 : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_loc_3017 m)
        have lie_bracket_eq_zero_of_ne : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (invariant_spanning_basis_change.coeff_le_valuation_sum b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [lie_bracket_eq_zero_of_ne]
        refine (invariant_spanning_basis_change.functional_sub_le_of_replacement b.1 h_loc_3002 wed_100 hle_121).trans (max_le le_rfl ?_)
        refine (invariant_spanning_basis_change.bound_of_disjoint_prime_supports b.1 h_loc_3002 _ _ fun m => Submodule.smul_mem _ _ (h_loc_3017 m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [invariant_spanning_basis_change.smul_eq_cast_mul_vec b.1 h_loc_3002 _ (h_loc_3017 m)]
        exact (mul_le_of_le_one_right zero_le (h_loc_1323 m)).trans (hleft m)
  have h_loc_1834 : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 h_loc_4606)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_loc_3017 m)
      have h_loc_2066 : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := smo_100 β hβ
        rw [h_mem_985 _ _ _ hq hsum, h_loc_24863 _ _ _ h_loc_3017]
        simp only [h_loc_10415]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← lie_weight_generator] at h_loc_2066
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub h_loc_2066) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have h_loc_18314 : ρ = P.card + r := by
    rw [← hρ]
    exact PeriodPairCorrespondence.linear_independent_smul_generator h_loc_14025 h_loc_1834
  have hpos : 0 < P.card + r := h_loc_18314 ▸ hρ ▸ invariant_spanning_basis_change.finrank_pos_of_monic_relation exists_map_of_projective_relations hg
  subst h_loc_18314
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.monodromy_comparison_condition → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.adj_100 β ∈ P then Fin.castAdd r (en.symm ⟨S.adj_100 β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (h_mem_2362 _ (en m).2).1
  have h_loc_17195 : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have h_linIndep_44 : LinearIndependent Ω η' := by
    have := h_loc_14025.integral_extension_map.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have h_mem_124 : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (h_loc_3017 m)
    | right l => simpa [η'] using (h_le_6316 l).1
  have h_loc_8992 : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, h_ne_zero_1046, hm⟩ := invariant_spanning_basis_change.projective_matrix_descent η η' hind h_linIndep_44 fun i => hlo_136 ▸ h_mem_124 i
  refine ⟨m, w, io, h_ne_zero_1046, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, invariant_spanning_basis_change.divided_difference_bound exists_map_of_projective_relations hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_loc_17195]
    exact h_loc_14025
  · refine invariant_spanning_basis_change.valued_family_condition_of_bounded_span b.1 _ η' h_linIndep_44 (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : frame_valuation X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [invariant_spanning_basis_change.smul_eq_cast_mul_vec b.1 h_loc_3002 _ (h_loc_3017 m)]
          exact (mul_le_of_le_one_right zero_le (h_loc_1323 m)).trans (h_mem_2362 _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (h_loc_3017 m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (h_loc_3017 m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := smo_100 β hβ
        rw [h_loc_18818 _ _ _ (h_loc_3017 m), h_loc_10415]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(h_le_6316 l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (h_le_6316 l).1 (he.apply l).le).2 ?_⟩
        rw [(h_le_6316 l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, h_mem_1049⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [h_loc_1834]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (invariant_spanning_basis_change.coeff_le_valuation_sum b.1 h_loc_14025 a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (h_mem_1049 _ (en m).2)
        rwa [h_loc_18213, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := invariant_spanning_basis_change.divided_difference_bound exists_map_of_projective_relations hB hM hP β hβ
      have h_loc_22284 : S.adj_100 (S.adj_100 β) ∈ P := by rw [S.pointwise_refl_eq_1]; exact hβ
      simp only [io, hβ, hβ', h_loc_22284, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.pointwise_refl_eq_1 β)
    · by_cases hβ' : S.adj_100 β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.pointwise_refl_eq_1]
  · intro β hβ β' hβ' h_loc_3846
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at h_loc_3846
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ h_loc_3846))
  · intro β hβ
    obtain ⟨m, rfl⟩ := smo_100 β hβ
    rw [h_loc_8992]
    simpa [w] using (h_mem_2362 _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (h_loc_8992 m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := smo_100 β hβ
    rw [congrFun h_loc_17195 j, h_loc_8992]
    have h_mem_1935 := invariant_spanning_basis_change.local_section_valuation_estimate exists_map_of_projective_relations hB hM (h_loc_4606 j) (h_loc_14025.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.Pol_101 (en m) := by
      split_ifs
      · exact invariant_spanning_basis_change.polynomial_atlas_sub_mem exists_map_of_projective_relations h_mem_1935 (invariant_spanning_basis_change.one_mem_polynomial_atlas exists_map_of_projective_relations _)
      · rw [sub_zero]
        exact h_mem_1935
    refine ((h_mem_2362 _ (en m).2).2.2.2 _ hz).2 ?_
    have h_loc_19334 : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, h_loc_10415]
      | right l =>
        simp only [h, Fin.append_right, (h_le_6316 l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have wed_100 : ∀ x : Place_1 Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.val_sub_1 exists_map_of_projective_relations.has_100 (h_mem_1935.1 x hx) ((invariant_spanning_basis_change.one_mem_polynomial_atlas exists_map_of_projective_relations _).1 x hx), x.val_100 exists_map_of_projective_relations.has_100]
      · rw [sub_zero, sub_zero]
    rw [wed_100 _ (hy _), wed_100 _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := h_loc_19334
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
