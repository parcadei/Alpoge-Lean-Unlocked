module
public import P.DistLeOfRareResidueError_M07926
@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
open Finsupp Submodule
section Ring
variable {R : Type} [CommRing R] {g g' : finitary_linear_group R} {d : ℕ}
abbrev map_aeval_eq_zero_of_ker_le (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem exists_finite_eval_expansion {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ map_aeval_eq_zero_of_ker_le R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem single_one_mem_chart {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ map_aeval_eq_zero_of_ker_le R s :=
  single_mem_supported R 1 h
theorem linearized_chart_eq_span (s : Finset ℕ) : map_aeval_eq_zero_of_ker_le R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R (s : Set ℕ)
theorem map_mem_chart (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {a : ℕ →₀ R} (ha : a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) :
    g.1 a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d) := by
  rw [linearized_chart_eq_span] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (linearized_chart_eq_span _).le (exists_finite_eval_expansion.2 (hg.2 l (by simpa using hl)))
theorem fixes_supported_tail (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) :
    g.1 a = a := by
  rw [supported_eq_span_single] at ha
  exact LinearMap.eqOn_span' (f := g.val.toLinearMap) (g := LinearMap.id)
    (by rintro _ ⟨l, hl, rfl⟩; exact hg.1 l (not_lt.1 hl)) ha
theorem exists_uniform_indep_residue_pair (d : ℕ) (a : ℕ →₀ R) :
    ∃ b ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d}, a = b + c :=
  ⟨a.filter (· < d), (mem_supported R _).2 fun l hl => by simp_all, a.filter (fun l => ¬l < d),
    (mem_supported R _).2 fun l hl => by simp_all, (filter_add_filter_not a (· < d)).symm⟩
theorem eq_zero_of_disjoint_support {c : ℕ →₀ R} (h : c ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d))
    (h' : c ∈ supported R R {l | ¬l < d}) : c = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun l hl => ?_)
  exact (mem_supported R c).1 h' hl (by simpa using (mem_supported R c).1 h hl)
theorem exists_bounded_weight_map (d : ℕ) : finitary_linear_group.GeneratedFunctionAlgebra (1 : finitary_linear_group R) d :=
  ⟨fun _ _ => rfl, fun _ hl => support_single_subset.trans (by simpa using hl)⟩
theorem generated_function_algebra_mono (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {d' : ℕ} (h : d ≤ d') : finitary_linear_group.GeneratedFunctionAlgebra g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  by_cases h0 : l < d
  · exact (hg.2 l h0).trans (Finset.range_subset_range.2 h)
  · rw [hg.1 l (not_lt.1 h0)]; exact support_single_subset.trans (by simpa using hl)
theorem generated_function_algebra_mul (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g' d) : finitary_linear_group.GeneratedFunctionAlgebra (g * g') d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [Subgroup.coe_mul, LinearEquiv.mul_apply]
  · rw [hg'.1 l hl, hg.1 l hl]
  · exact exists_finite_eval_expansion.1 (map_mem_chart hg (map_mem_chart hg' (single_one_mem_chart (Finset.mem_range.2 hl))))
theorem mem_chart_of_image_mem (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {a : ℕ →₀ R} (ha : g.1 a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) :
    a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_uniform_indep_residue_pair d a
  rw [map_add, fixes_supported_tail hg hc] at ha
  rwa [eq_zero_of_disjoint_support (by simpa using (map_aeval_eq_zero_of_ker_le R _).sub_mem ha (map_mem_chart hg hb)) hc, add_zero]
theorem integral_transform_inv (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d :=
  ⟨fun l hl => g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm),
    fun l hl => exists_finite_eval_expansion.1 (mem_chart_of_image_mem hg (a := g.val.symm _)
      (by rw [g.val.apply_symm_apply]; exact single_one_mem_chart (Finset.mem_range.2 hl)))⟩
theorem linearized_chart_map_eq_self (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    (map_aeval_eq_zero_of_ker_le R (Finset.range d)).map g.1.toLinearMap = map_aeval_eq_zero_of_ker_le R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ => h ▸ map_mem_chart hg ha) fun a ha => ⟨g.val.symm a,
    mem_chart_of_image_mem hg (by rwa [g.val.apply_symm_apply]), g.val.apply_symm_apply a⟩
def finitary_rank_one_update (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : finitary_linear_group R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem finitary_rank_one_update_apply {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (finitary_rank_one_update ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem rank_one_update_generated {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) :
    finitary_linear_group.GeneratedFunctionAlgebra (finitary_rank_one_update ψ w h hψ) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [finitary_rank_one_update_apply]
  · rw [h₁ l hl, zero_smul, add_zero]
  · exact exists_finite_eval_expansion.1 (add_mem (single_one_mem_chart (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))
theorem eq_sum_coeff_mul_pow {a : ℕ →₀ R} (ha : a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => a l • single l (1 : R)) d]
  conv_lhs => rw [← sum_single a]
  rw [sum_of_support_subset a (exists_finite_eval_expansion.1 ha) (fun l c => single l c) (by simp)]
  simp
theorem is_unit_permuted_coordinate_matrix (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  let N : Matrix (Fin d) (Fin d) R := .of fun β γ => g⁻¹.val (single (β : ℕ) 1) (π γ)
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := N) ?_)
  ext α γ
  have key : g⁻¹.val (g.val (single (π α : ℕ) 1)) = single (π α : ℕ) 1 := by
    simp [← LinearEquiv.mul_apply, ← Subgroup.coe_mul]
  rw [eq_sum_coeff_mul_pow ((mem_supported _ _).2 (Finset.coe_subset.2 (hg.2 _ (π α).2))), map_sum] at key
  have key := congrArg (fun x : ℕ →₀ R => x (π γ : ℕ)) key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp only [Matrix.mul_apply, N, Matrix.of_apply, key, Matrix.one_apply, single_apply,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
end Ring
section Field
variable {F : Type} [Field F] {d : ℕ}
theorem finrank_scalar_extension (s : Finset ℕ) : Module.finrank F (map_aeval_eq_zero_of_ker_le F s) = s.card := by
  rw [(supportedEquivFinsupp (M := F) (R := F) (s : Set ℕ)).finrank_eq,
    Module.finrank_finsupp_self]; simp
theorem exists_finitary_basis_change {b : ℕ → ℕ →₀ F}
    (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = map_aeval_eq_zero_of_ker_le F (Finset.range d)) :
    ∃ g : finitary_linear_group F, finitary_linear_group.GeneratedFunctionAlgebra g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  classical
  let w : ℕ → ℕ →₀ F := fun l => if l < d then b l else single l 1
  have hlo : ∀ l ∈ (Finset.range d : Set ℕ), w l = b l := fun l hl => by
    simp [w, by simpa using hl]
  have hhi : ∀ l ∈ {l | ¬l < d}, w l = single l 1 := fun l hl => by simp [w, hl.out]
  have h_loc_23147 : (Finset.range d : Set ℕ) ∪ {l | ¬l < d} = Set.univ := by ext; simp [lt_or_ge]
  have hei_109 : span F (w '' (Finset.range d)) = map_aeval_eq_zero_of_ker_le F (Finset.range d) := by
    rw [← hs, Set.image_congr hlo]
  have h_loc_13721 : span F (w '' {l | ¬l < d}) = supported F F {l | ¬l < d} := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F w := by
    rw [← linearIndepOn_univ_iff, ← h_loc_23147]
    refine (hb.congr fun l hl => (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl => (hhi l hl).symm) ?_
    rw [hei_109, h_loc_13721]
    exact disjoint_supported_supported (Set.disjoint_left.2 fun l hl h => h (by simpa using hl))
  have commuting_matrix_polynomial_relation : ⊤ ≤ span F (Set.range w) := by
    rw [← supported_univ (M := F) (R := F), ← h_loc_23147, supported_union, ← map_aeval_eq_zero_of_ker_le, ← hei_109, ← h_loc_13721]
    exact sup_le (span_mono (Set.image_subset_range _ _)) (span_mono (Set.image_subset_range _ _))
  let E := Finsupp.basisSingleOne.equiv (Module.Basis.mk hli commuting_matrix_polynomial_relation) (Equiv.refl ℕ)
  have hE : ∀ l, E (single l 1) = w l := fun l =>
    (Finsupp.basisSingleOne.equiv_apply l _ _).trans (Module.Basis.mk_apply hli commuting_matrix_polynomial_relation l)
  refine ⟨⟨E, eventually_atTop.2 ⟨d, fun n hn => (hE n).trans (hhi n (not_lt.2 hn))⟩⟩,
    ⟨fun l hl => (hE l).trans (hhi l (not_lt.2 hl)), fun l hl => ?_⟩,
    fun l hl => (hE l).trans (hlo l (by simpa using hl))⟩
  change (E _).support ⊆ Finset.range d
  rw [hE, hlo l (by simpa using hl)]
  exact Finset.coe_subset.1 ((mem_supported _ _).1
    (hs ▸ subset_span (Set.mem_image_of_mem b (Finset.mem_range.2 hl))))
open Classical in
private theorem map_filtered_chart_eq_span {b : ℕ → ℕ →₀ F} {g : finitary_linear_group F}
    (hgb : ∀ l < d, g.1 (single l 1) = b l)
    {t : Set (ℕ →₀ F)} (ht : t ⊆ b '' (Finset.range d : Set ℕ)) :
    (map_aeval_eq_zero_of_ker_le F ((Finset.range d).filter (fun l => b l ∈ t))).map g.1.toLinearMap = span F t := by
  rw [linearized_chart_eq_span, map_span, ← Set.image_comp]
  congr 1; ext x; constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hl
    simpa [hgb l hl.1] using hl.2
  · intro hx
    obtain ⟨l, hl, rfl⟩ := ht hx
    rw [Finset.mem_coe, Finset.mem_range] at hl
    exact ⟨l, by simp [hl, hx], by simp [hgb l hl]⟩
theorem exists_generated_algebra_range {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ map_aeval_eq_zero_of_ker_le F (Finset.range d))
    (h' : S' ≤ map_aeval_eq_zero_of_ker_le F (Finset.range d)) : ∃ (g : finitary_linear_group F) (s s' : Finset ℕ), finitary_linear_group.GeneratedFunctionAlgebra g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (map_aeval_eq_zero_of_ker_le F s).map g.1.toLinearMap ∧
      S' = (map_aeval_eq_zero_of_ker_le F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, exc_101, h_loc_22273, h_linIndep_47⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at h_loc_22273
  have h_linIndep_47 : LinearIndepOn F id t0 := h_linIndep_47
  have ring_hom_ext_of_surjective_mod : ∀ U : Submodule F (ℕ →₀ F), S ⊓ S' ≤ U →
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U := fun U hU => by
    obtain ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_extension h_linIndep_47
      fun x hx => hU (exc_101 hx)
    exact ⟨t, h0t, hli, le_antisymm (span_le.2 htU) (by simpa using hUt)⟩
  obtain ⟨t1, hei_103, h_linIndep_5, rfl⟩ := ring_hom_ext_of_surjective_mod S inf_le_left
  obtain ⟨t2, h_ne_143, h_linIndep_78, rfl⟩ := ring_hom_ext_of_surjective_mod S' inf_le_right
  have h_loc_6531 : LinearIndepOn F id (t1 ∪ t2 \ t0) := h_linIndep_5.union (h_linIndep_78.mono Set.sdiff_subset) <|
    disjoint_def.2 fun x hx1 hx2 => by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel h_ne_143 ▸ h_linIndep_78)).2.2
      simp only [Set.image_id] at *
      exact disjoint_def.1 this x (h_loc_22273 ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2
  obtain ⟨w, hwV, huw, h_loc_5380, h_arg_12535⟩ := exists_linearIndepOn_extension h_loc_6531 (Set.union_subset
    (fun x hx => h (subset_span hx)) fun x hx => h' (subset_span hx.1))
  have h_loc_20837 : span F w = map_aeval_eq_zero_of_ker_le F (Finset.range d) :=
    le_antisymm (span_le.2 hwV) (by simpa using h_loc_5380)
  have : Fintype w := @Fintype.ofFinite _ <| LinearIndependent.finite_of_le_span_finite _
    h_arg_12535.linearIndependent ((fun l => single l 1) '' (Finset.range d : Set ℕ))
    (by rintro _ ⟨x, rfl⟩; rw [← supported_eq_span_single]; exact hwV x.2)
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_eq_coe_toFinset_card,
      ← finrank_span_set_eq_card h_arg_12535, h_loc_20837, finrank_scalar_extension])
  obtain ⟨g, hg, hgb⟩ := exists_finitary_basis_change
    ((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ h_arg_12535)) (hb.image_eq ▸ h_loc_20837)
  have h2 : t2 ⊆ t1 ∪ t2 \ t0 := fun x hx =>
    (em (x ∈ t0)).elim (.inl ∘ (hei_103 ·)) (.inr ⟨hx, ·⟩)
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (map_filtered_chart_eq_span hgb (hb.image_eq ▸ Set.subset_union_left.trans huw)).symm,
    (map_filtered_chart_eq_span hgb (hb.image_eq ▸ h2.trans huw)).symm⟩
end Field
end Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
