import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342
import P.NormalLevelIterationBound_M07577

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField exists_nonsingular_matrix
open scoped NNReal Classical

theorem valuation_extension_bound_holds : valuation_extension_bound_10 := by
  intro k transcendence_basis_specialization_step L Ω _ _ _ t hB r ν P a hν ha
  have exi_136 := k.valuation_matrix_of_block_normal_form hB
  obtain ⟨N, r', e, hlo_136, log_height_rat_cast_le_1, -⟩ := hν.2
  obtain ⟨k₀, hk⟩ := transcendence_basis_specialization_step.submodule_bound L Ω t hB (Fin (r + 1) → Ω) ν ⊤ hν
  obtain ⟨A, hA⟩ := hk k₀ le_rfl
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ v : Fin (r + 1) → Ω, ∃ α : Fin r' → Ω, ∑ i, α i • e i = v := fun v =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hlo_136 ▸ Submodule.mem_top)
  choose co co_mul_vec_eq_map_of_real_mul_vec using co_mul_vec_eq_map_of_real_mul_vec
  obtain ⟨N', hNN', hN'⟩ : ∃ N' : IterateUpperBound L t, N.1 ≤ N'.1 ∧ ∀ v ∈ A ∪ P, ∀ i, co v i ∈ N'.1 := by
    obtain ⟨N', h1, h2, -⟩ := exi_136.level N ((A ∪ P).biUnion fun v => Finset.univ.image (co v))
    exact ⟨N', h1, fun v wed_100 i => h2 _ (Finset.mem_biUnion.2 ⟨v, wed_100, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
  obtain ⟨s, hs⟩ := exi_136.finite N' (fun b => b.1 a = 1) ⟨a, ha, fun b hb => hb⟩
  obtain ⟨b₀⟩ := k.exists_weighted_extension hB
  have exc_101 : t ≠ 0 := hB.trans.ne_zero
  let τ : AbsoluteValueExtensionPoint L t → Ω := fun b => if b.1 t ≤ 1 then 1 else t ^ k₀
  have h_le_4907 : ∀ b, τ b ≠ 0 := fun b => by
    dsimp only [τ]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ exc_101
  have hτ : ∀ b : AbsoluteValueExtensionPoint L t, b.1 (τ b) = max 1 (b.1 t) ^ k₀ := fun b => by
    dsimp only [τ]
    split_ifs with h
    · simp [max_eq_left h]
    · rw [map_pow, max_eq_right (not_le.1 h).le]
  have hpos : ∀ b : AbsoluteValueExtensionPoint L t, 0 < max 1 (b.1 t) ^ k₀ := fun b =>
    pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hQ : ∀ (b : AbsoluteValueExtensionPoint L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1 := fun b q => by
    rw [local_data_add_nsmul (hν.1 b), map_inv₀, hτ, inv_mul_le_iff₀ (hpos b), mul_one]
    exact ((hA b).1 q q.2).2
  have hgen : ∀ (b : AbsoluteValueExtensionPoint L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) := by
    intro b v wed_100
    obtain ⟨c, hc, h_le_1258⟩ := (hA b).2 (τ b • v) Submodule.mem_top
      (by rw [local_data_add_nsmul (hν.1 b), hτ]; exact mul_le_of_le_one_right' wed_100)
    refine ⟨fun q => c q, fun q => hc q, ?_⟩
    have hv' : v = (τ b)⁻¹ • (τ b • v) := by rw [smul_smul, inv_mul_cancel₀ (h_le_4907 b), one_smul]
    rw [hv', h_le_1258, Finset.smul_sum, Finset.sum_coe_sort A (fun q => c q • ((τ b)⁻¹ • q))]
    exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
  have hunit : ∀ (b : AbsoluteValueExtensionPoint L t) (p : Fin (r + 1) → Ω), p ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ ν b (c • p) = 1 :=
    fun b p hp => exists_commuting_lattice_unit (hν.1 b) hp
  choose! cn h_le_7427 uniform_point_valuation_bound using hunit
  have h_loc_6107 : (Pi.single 0 1 : Fin (r + 1) → Ω) ≠ 0 := by
    intro h
    simpa using congr_fun h 0
  let Con : Finset (AbsoluteValueExtensionPoint L t × (Fin (r + 1) → Ω)) :=
    insert (b₀, cn b₀ (Pi.single 0 1) • Pi.single 0 1)
      ((s ×ˢ P.filter (· ≠ 0)).image fun x => (x.1, cn x.1 x.2 • x.2))
  have h_loc_10714 : ∀ x ∈ Con, ν x.1 x.2 = 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact uniform_point_valuation_bound b₀ _ h_loc_6107
    · obtain ⟨⟨b, p⟩, hmem, rfl⟩ := Finset.mem_image.1 hx
      exact uniform_point_valuation_bound b p (Finset.mem_filter.1 (Finset.mem_product.1 hmem).2).2
  obtain ⟨h, hη, h_loc_1051⟩ := normal_level_iteration_bound k hB hν.1 e N' A co co_mul_vec_eq_map_of_real_mul_vec (fun v wed_100 => hN' v (Finset.mem_union_left _ wed_100))
    τ hQ hgen Con h_loc_10714 r le_rfl
  have hli : LinearIndependent Ω h := by
    have h1 := (h_loc_1051 _ (Finset.mem_insert_self _ _)).integral_extension_map
    have h2 : LinearIndependent Ω (fun j => (τ b₀)⁻¹ • h j) := by
      simpa using h1.comp Fin.succ (Fin.succ_injective _)
    have h3 := h2.units_smul (fun _ => Units.mk0 (τ b₀) (h_le_4907 b₀))
    convert h3 using 1
    funext j
    simp [Units.smul_def, smul_smul, h_le_4907 b₀]
  have eva_108 : Submodule.span Ω (Set.range h) ≠ ⊤ := by
    intro htop
    have h1 : finrank Ω (Submodule.span Ω (Set.range h)) ≤ r := by
      simpa [Set.finrank] using finrank_range_le_card (R := Ω) h
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span Ω (Set.range h) := by
    by_contra hc
    exact eva_108 (eq_top_iff.2 fun x _ => not_not.1 fun hx => hc ⟨x, hx⟩)
  refine ⟨Matrix.of (Fin.snoc h w), ?_, ?_⟩
  · have h_linIndep_29 : LinearIndependent Ω (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) :=
      linearIndependent_finSnoc.2 ⟨hli, hw⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of (Fin.snoc h w))).1 h_linIndep_29)).ne_zero
  intro b' hb' p hp v wed_100
  have h_loc_7603 : (fun i : Fin r => Matrix.of (Fin.snoc h w) i.castSucc) = h := by
    funext i
    show (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) i.castSucc = h i
    simp
  rw [h_loc_7603] at wed_100
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 wed_100
  obtain ⟨b, hbs, h_loc_19963⟩ := (hs b').resolve_left hb'
  obtain ⟨γ, hγ⟩ := exi_136.conj N' b b' fun x hx => (h_loc_19963 x hx).symm
  have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
  have homogeneous_component_mem_move := log_height_rat_cast_le_1 (eventually_plane_integral_estimate hNN' γ) b b' fun x => by rw [restrict_aut_apply]; exact hγ x
  choose η h_irred_9 h_loc_8659 using hη
  have h_loc_6042 : ∀ n, co p n ∈ N'.1 := hN' p (Finset.mem_union_right _ hp)
  have h_loc_14233 : ∀ d' : Fin r → Ω, p + ∑ j, d' j • h j = ∑ n, (co p n + ∑ j, d' j * η j n) • e n := by
    intro d'
    simp only [h_loc_8659, add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, Finset.smul_sum, co_mul_vec_eq_map_of_real_mul_vec p]
    rw [Finset.sum_comm]
  have e1 : ν b' p = ν b p := by
    conv_lhs => rw [← co_mul_vec_eq_map_of_real_mul_vec p]
    rw [homogeneous_component_mem_move]
    congr 1
    conv_rhs => rw [← co_mul_vec_eq_map_of_real_mul_vec p]
    exact Finset.sum_congr rfl fun n _ => by rw [restrict_aut_apply, hfix _ (h_loc_6042 n)]
  have e2 : ν b' (p + ∑ j, d j • h j) = ν b (p + ∑ j, γ (d j) • h j) := by
    rw [h_loc_14233 d, homogeneous_component_mem_move, h_loc_14233 fun j => γ (d j)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [restrict_aut_apply, map_add, map_sum, map_mul, hfix _ (h_loc_6042 n), hfix _ (h_irred_9 _ n)]
  rw [e1, e2]
  by_cases hp0 : p = 0
  · rw [hp0, norm_zero_1 (hν.1 b)]
    exact zero_le
  have hx : (b, cn b p • p) ∈ Con := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨(b, p), Finset.mem_product.2 ⟨hbs, Finset.mem_filter.2 ⟨hp, hp0⟩⟩, rfl⟩)
  have hmem : cn b p • ∑ j, γ (d j) • h j ∈ Submodule.span Ω (Set.range fun j => (τ b)⁻¹ • h j) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    have : h j = τ b • ((τ b)⁻¹ • h j) := by rw [smul_smul, mul_inv_cancel₀ (h_le_4907 b), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h4 := exists_nonsingular_matrix.valued_family_condition.valuation_le_add_of_mem_span (h_loc_1051 _ hx) hmem
  rw [← smul_add, local_data_add_nsmul (hν.1 b), local_data_add_nsmul (hν.1 b)] at h4
  exact le_of_mul_le_mul_left h4 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_le_7427 b p hp0)))

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
