import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

namespace ValuationIndependence_1

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem map_fin_append {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem sum_append_smul (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem mem_of_span_range_eq {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem sup_append (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem sup_zero_valuation (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem valued_family_append_left_1 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : valued_family_condition b ν (Fin.append e₀ e₁)) : valued_family_condition b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [sum_append_smul, sup_append, sup_zero_valuation] at h1
  simpa using h1

theorem exists_kernel_expansion_of_map_eq_sum {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (wed_100 : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem wed_100 (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [sum_append_smul, hx, sub_add_cancel]⟩

theorem quotient_sum_smul_eq (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    exists_factor_cyclic_quotient ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have h_loc_1877 : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (mem_of_span_range_eq hk i)).1
  have matrix_comparison_of_local_data : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_span_range_eq hk i)).2
  unfold exists_factor_cyclic_quotient
  congr 1
  ext s
  constructor
  · rintro ⟨v, wed_100, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := exists_kernel_expansion_of_map_eq_sum hk hc a wed_100 hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [sum_append_smul]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (h_loc_1877 i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [sum_append_smul, map_add, map_sum, map_smul, matrix_comparison_of_local_data]

theorem valued_family_append_kernel {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : valued_family_condition b ν (Fin.append k c)) : valued_family_condition b (exists_factor_cyclic_quotient ν f W) fun j => f (c j) := by
  intro a
  show exists_factor_cyclic_quotient ν f W (∑ j, a j • f (c j)) = _
  rw [quotient_sum_smul_eq ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, sup_append]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [sup_zero_valuation]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem exists_filtered_section_pair (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := adapted_coordinates_span (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := adapted_coordinates_span (W.map f)
  choose c h_loc_17032 hcf using fun j => Submodule.mem_map.mp (adapted_coordinate_mem (W.map f) j)
  have he : (fun j => f (c j)) = exists_valuation_adapted_coordinates (W.map f) := funext hcf
  exact ⟨_, _, exists_valuation_adapted_coordinates (W ⊓ LinearMap.ker f), c, valuation_condition_of_analytic_hypotheses, val_151, h_loc_17032, he ▸ hy1, he ▸ hy2⟩

theorem independent_append_of_independent_images {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have matrix_comparison_of_local_data : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_span_range_eq hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), sum_append_smul] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, matrix_comparison_of_local_data] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem span_lifts_sup_kernel {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (mem_of_span_range_eq hk i)).1
    | right j => simpa using hc j
  · intro v wed_100
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem wed_100
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := exists_kernel_expansion_of_map_eq_sum hk hc a wed_100 ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem derivation_complement_of_bracket {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem span_append_kernel_lifts (hN : valuation_extension_criterion) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (h_loc_1051 : valued_family_condition b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    eta_100 (compact_chart_density_gluing Ω ν (Fin.append k c)) = eta_100 (compact_chart_density_gluing Ω ν k) + eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_span_range_eq he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using mem_of_span_range_eq he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ mem_of_span_range_eq hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : compact_chart_density_gluing Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).log_derivative_eq_derivative_mul_inv_prod ν n e₀ (Matrix.of g₁) (valued_family_append_left_1 h_loc_1051)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : compact_chart_density_gluing Ω (exists_factor_cyclic_quotient ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).log_derivative_eq_derivative_mul_inv_prod (exists_factor_cyclic_quotient ν f W) m (fun j => f (e₁ j)) h (valued_family_append_kernel he₀ he1 h_loc_1051)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : compact_chart_density_gluing Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).log_derivative_eq_derivative_mul_inv_prod ν (n + m) (Fin.append e₀ e₁) G h_loc_1051
  have dif_105 : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hne_106 : G.det ≠ 0 := derivation_complement_of_bracket G (hG ▸ hi)
  rw [dif_105] at hne_106
  rw [v1, v2, v3, dif_105, map_mul, val_131]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hne_106)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hne_106)

end Local

section absolute_value_sum_dedekind_condition

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem adapted_family_of_kernel_splitting {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : is_adapted_family N ν (Fin.append k c)) :
    is_adapted_family N (fun b => exists_factor_cyclic_quotient (ν b) f W) fun j => f (c j) := by
  intro γ b b' h_cont_63 a
  show exists_factor_cyclic_quotient (ν b') f W (∑ j, a j • f (c j)) = exists_factor_cyclic_quotient (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [quotient_sum_smul_eq (ν b') hk hc a, quotient_sum_smul_eq (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' h_cont_63 (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [map_fin_append (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' h_cont_63 (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [map_fin_append (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end absolute_value_sum_dedekind_condition

end ValuationIndependence_1

open Module ValuationIndependence_1

theorem adapted_valuation_basis_reduction : valued_field_hypothesis_1 := by
  intro hN hM hSub h_arg_1597 _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, pairing_sub_left⟩ := exists_filtered_section_pair f W
  have hi := independent_append_of_independent_images hk hki hfi
  have hs := span_lifts_sup_kernel hk hc pairing_sub_left
  have h_analytic_53 : is_bounded_subspace ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, log_size_le⟩, matrix_differential_eq⟩ := h_arg_1597 L Ω t hB V V' V'' ν _ _ h_analytic_53 hi
  have hq : is_bounded_subspace (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).period_pair_map (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), pairing_sub_left,
      adapted_family_of_kernel_splitting hk hc log_size_le, ?_⟩
    obtain ⟨a, ha, hp⟩ := matrix_differential_eq
    exact ⟨a, ha, fun b hb => valued_family_append_kernel hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : is_bounded_subspace ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : is_bounded_subspace (fun b => exists_factor_cyclic_quotient (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [pairing_sub_left]; exact hq
  obtain ⟨hK1, hK2, -⟩ := h_arg_1597 L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨h_loc_3705, h_le_3344, -⟩ := h_arg_1597 L Ω t hB V' V' V' (fun b => exists_factor_cyclic_quotient (ν b) f W) m _ hq' hfi
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) (Fin.append k c))) =
      (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) k)) + fun b => eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, h_loc_1051⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := PeriodPairCorrespondence.linear_independent_smul_generator (valued_family_append_left_1 h_loc_1051) h₀
    have rea_104 : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := PeriodPairCorrespondence.linear_independent_smul_generator h_loc_1051 h₁
    have det_eq_weight_two_minor : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have eval2_smul_of_is_homogeneous : s = m := by omega
    subst hrn eval2_smul_of_is_homogeneous
    exact span_append_kernel_lifts hN h₀ h₁ h_loc_1051 hk hc hi
  have e1 : weighted_subspace_height ν W = mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : weighted_subspace_height ν (W ⊓ LinearMap.ker f) = mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) k) := by
    rw [← hK2, hk]
  have spe_100 : weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) =
      mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient (ν b) f W) fun j => f (c j)) := by
    rw [← h_le_3344, pairing_sub_left]
  rw [e1, e2, spe_100, exists_ad_nilpotent_eigenvector_of_row_pairings, (hM L Ω t hB).valuation_extension_condition_77.add _ _ hK1 h_loc_3705]
  ring

end w_arith.IntermediateFieldIndependence_2
