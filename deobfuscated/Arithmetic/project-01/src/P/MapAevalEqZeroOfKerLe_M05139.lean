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

abbrev map_aeval_eq_zero_of_ker_le (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) := supported R R (s : Set ℕ)

theorem exists_finite_eval_expansion {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ map_aeval_eq_zero_of_ker_le R s ↔ a.support ⊆ s := by
  rw [mem_supported, Finset.coe_subset]
theorem single_one_mem_chart {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ map_aeval_eq_zero_of_ker_le R s :=
  single_mem_supported R 1 h
theorem linearized_chart_eq_span (s : Finset ℕ) : map_aeval_eq_zero_of_ker_le R s = span R ((fun l => single l (1 : R)) '' s) := supported_eq_span_single R _

theorem map_mem_chart (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {a : ℕ →₀ R} (ha : a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) : g.1 a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d) := by
  have : (map_aeval_eq_zero_of_ker_le R (Finset.range d)).map g.1.toLinearMap ≤ map_aeval_eq_zero_of_ker_le R (Finset.range d) := by
    conv_lhs => rw [linearized_chart_eq_span, map_span]
    rw [span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact exists_finite_eval_expansion.2 (hg.2 l (by simpa using hl))
  exact this ⟨a, ha, rfl⟩

theorem fixes_supported_tail (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) : g.1 a = a := by
  rw [supported_eq_span_single] at ha
  refine LinearMap.eqOn_span (f := g.1.toLinearMap) (g := LinearMap.id) ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact hg.1 l (not_lt.1 hl)

theorem exists_uniform_indep_residue_pair (d : ℕ) (a : ℕ →₀ R) : ∃ b ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d},
    a = b + c :=
  ⟨a.filter (· < d), exists_finite_eval_expansion.2 fun l hl => by simp_all, a.filter (¬ · < d), fun l hl => by simp_all,
    (filter_add_filter_not a _).symm⟩

theorem eq_zero_of_disjoint_support {c : ℕ →₀ R} (h : c ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) (h' : c ∈ supported R R {l | ¬l < d}) :
    c = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun l hl => h' hl (by simpa using h hl))

theorem exists_bounded_weight_map (d : ℕ) : finitary_linear_group.GeneratedFunctionAlgebra (1 : finitary_linear_group R) d :=
  ⟨fun _ _ => rfl, fun _ hl => exists_finite_eval_expansion.1 (single_one_mem_chart (Finset.mem_range.2 hl))⟩
theorem generated_function_algebra_mono (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {d' : ℕ} (h : d ≤ d') : finitary_linear_group.GeneratedFunctionAlgebra g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hd | hd
  · exact (hg.2 l hd).trans (Finset.range_mono h)
  · rw [hg.1 l hd]
    exact exists_finite_eval_expansion.1 (single_one_mem_chart (Finset.mem_range.2 hl))
theorem generated_function_algebra_mul (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g' d) : finitary_linear_group.GeneratedFunctionAlgebra (g * g') d :=
  ⟨fun l hl => by rw [Subgroup.coe_mul, LinearEquiv.mul_apply, hg'.1 l hl, hg.1 l hl],
    fun l hl => exists_finite_eval_expansion.1 (map_mem_chart hg (exists_finite_eval_expansion.2 (hg'.2 l hl)))⟩
theorem mem_chart_of_image_mem (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {a : ℕ →₀ R} (ha : g.1 a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) :
    a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_uniform_indep_residue_pair d a
  rw [map_add, fixes_supported_tail hg hc, Submodule.add_mem_iff_right _ (map_mem_chart hg hb)] at ha
  exact add_mem hb ha
theorem integral_transform_inv (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d := by
  refine ⟨fun l hl => ?_, fun l hl => exists_finite_eval_expansion.1 (mem_chart_of_image_mem hg ?_)⟩
  · conv_lhs => rw [← hg.1 l hl]
    exact g.1.symm_apply_apply _
  · exact (g.1.apply_symm_apply _).symm ▸ single_one_mem_chart (Finset.mem_range.2 hl)
theorem linearized_chart_map_eq_self (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : (map_aeval_eq_zero_of_ker_le R (Finset.range d)).map g.1.toLinearMap = map_aeval_eq_zero_of_ker_le R (Finset.range d) :=
  le_antisymm (map_le_iff_le_comap.2 fun _ => map_mem_chart hg) fun a ha =>
    ⟨g⁻¹.1 a, map_mem_chart (integral_transform_inv hg) ha, g.1.apply_symm_apply a⟩

def finitary_rank_one_update (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : finitary_linear_group R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem finitary_rank_one_update_apply {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ) (x : ℕ →₀ R) :
    (finitary_rank_one_update ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem rank_one_update_generated {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ) (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0)
    (h₂ : w ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) : finitary_linear_group.GeneratedFunctionAlgebra (finitary_rank_one_update ψ w h hψ) d :=
  ⟨fun l hl => by rw [finitary_rank_one_update_apply, h₁ l hl, zero_smul, add_zero], fun l hl => by
    rw [finitary_rank_one_update_apply]
    exact exists_finite_eval_expansion.1 (add_mem (single_one_mem_chart (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))⟩

theorem eq_sum_coeff_mul_pow {a : ℕ →₀ R} (ha : a ∈ map_aeval_eq_zero_of_ker_le R (Finset.range d)) : a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun β => a β • single β (1 : R)) d]
  conv_lhs => rw [← a.sum_single, a.sum_of_support_subset (exists_finite_eval_expansion.1 ha) _ fun i _ => single_zero i]
  simp

theorem is_unit_permuted_coordinate_matrix (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  refine IsUnit.of_mul_eq_one (Matrix.of fun β α : Fin d => g⁻¹.1 (single β 1) (π α)) ?_
  ext α α'
  have e := congrArg (fun x => g⁻¹.1 x (π α')) (eq_sum_coeff_mul_pow (map_mem_chart hg (single_one_mem_chart (Finset.mem_range.2 (π α).2))))
  simp only [map_sum, map_smul, coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← e, show g⁻¹.1 (g.1 (single (π α : ℕ) 1)) = single (π α : ℕ) 1 from g.1.symm_apply_apply _, single_apply,
    Matrix.one_apply]
  simp [Fin.ext_iff.symm]
end Ring

section Field
variable {F : Type} [Field F] {d : ℕ}

theorem finrank_scalar_extension (s : Finset ℕ) : Module.finrank F (map_aeval_eq_zero_of_ker_le F s) = s.card := by
  rw [(supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp

theorem exists_finitary_basis_change {b : ℕ → ℕ →₀ F} (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = map_aeval_eq_zero_of_ker_le F (Finset.range d)) :
    ∃ g : finitary_linear_group F, finitary_linear_group.GeneratedFunctionAlgebra g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  let φ := linearCombination F fun l => if l < d then b l else single l 1
  have low : ∀ a ∈ map_aeval_eq_zero_of_ker_le F (Finset.range d), φ a = linearCombination F b a := fun a ha => by
    rw [linearized_chart_eq_span] at ha
    refine LinearMap.eqOn_span ?_ ha
    rintro _ ⟨l, hl, rfl⟩
    simp [φ, show l < d by simpa using hl]
  have high : ∀ a ∈ supported F F {l | ¬l < d}, φ a = a := fun a ha => by
    rw [supported_eq_span_single] at ha
    refine LinearMap.eqOn_span (g := LinearMap.id) ?_ ha
    rintro _ ⟨l, hl, rfl⟩
    simp [φ, show ¬l < d from hl]
  rw [span_image_eq_map_linearCombination] at hs
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha => by
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_uniform_indep_residue_pair d a
    rw [map_add, low x hx, high y hy] at ha
    have hy0 : y = 0 := eq_zero_of_disjoint_support (d := d) (by
      rw [eq_neg_of_add_eq_zero_right ha]
      exact neg_mem (hs.le ⟨x, hx, rfl⟩)) hy
    rw [hy0, add_zero] at ha ⊢
    exact linearIndepOn_iff.1 hb x hx ha
  have surj : Function.Surjective φ := fun a => by
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_uniform_indep_residue_pair d a
    obtain ⟨x', hx', rfl⟩ := hs.ge hx
    exact ⟨x' + y, by rw [map_add, low x' hx', high y hy]⟩
  have fix : ∀ l, d ≤ l → φ (single l 1) = single l 1 := fun l hl => high _ (single_mem_supported F 1 hl.not_gt)
  have val : ∀ l < d, φ (single l 1) = b l := fun l hl => by simp [φ, hl]
  refine ⟨⟨LinearEquiv.ofBijective φ ⟨inj, surj⟩, eventually_atTop.2 ⟨d, fix⟩⟩, ⟨fix, fun l hl => ?_⟩, val⟩
  refine exists_finite_eval_expansion.1 (hs.le ⟨single l 1, single_one_mem_chart (Finset.mem_range.2 hl), ?_⟩)
  exact (low _ (single_one_mem_chart (Finset.mem_range.2 hl))).symm

private theorem formally_etale_derivation_extension {V : Type} [AddCommGroup V] [Module F V] {t : Set V} (ht : LinearIndepOn F id t)
    {S : Submodule F V} (h : t ⊆ S) : ∃ t', t ⊆ t' ∧ LinearIndepOn F id t' ∧ span F t' = S :=
  let ⟨t', h₁, h₂, h₃, h₄⟩ := exists_linearIndepOn_id_extension ht h
  ⟨t', h₂, h₄, le_antisymm (span_le.2 h₁) h₃⟩

private theorem exists_jointly_independent_spanning_sets {V : Type} [AddCommGroup V] [Module F V] (S S' : Submodule F V) :
    ∃ t t' : Set V, LinearIndepOn F id (t ∪ t') ∧ span F t = S ∧ span F t' = S' := by
  obtain ⟨t₀, -, i₀, h₀⟩ := formally_etale_derivation_extension (S := S ⊓ S') (linearIndepOn_empty F id) (Set.empty_subset _)
  obtain ⟨t, ht, i, h⟩ := formally_etale_derivation_extension i₀ (S := S) (subset_span.trans (h₀.le.trans inf_le_left))
  obtain ⟨t', ht', i', h'⟩ := formally_etale_derivation_extension i₀ (S := S') (subset_span.trans (h₀.le.trans inf_le_right))
  refine ⟨t, t', ?_, h, h'⟩
  have e : t ∪ t' = t ∪ (t' \ t₀) := by grind
  rw [e]
  refine i.id_union (i'.mono Set.sdiff_subset) (disjoint_def.2 fun x hx hx' => ?_)
  have hd := (linearIndepOn_union_iff (v := id) (s := t₀) (t := t' \ t₀) Set.disjoint_sdiff_right).1
    (by rwa [Set.union_sdiff_cancel ht'])
  simp only [Set.image_id] at hd
  exact disjoint_def.1 hd.2.2 x (h₀.ge ⟨h.le hx, h'.le (span_mono Set.sdiff_subset hx')⟩) hx'

theorem exists_generated_algebra_range {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ map_aeval_eq_zero_of_ker_le F (Finset.range d))
    (h' : S' ≤ map_aeval_eq_zero_of_ker_le F (Finset.range d)) : ∃ (g : finitary_linear_group F) (s s' : Finset ℕ), finitary_linear_group.GeneratedFunctionAlgebra g d ∧ s ⊆ Finset.range d ∧
      s' ⊆ Finset.range d ∧ S = (map_aeval_eq_zero_of_ker_le F s).map g.1.toLinearMap ∧ S' = (map_aeval_eq_zero_of_ker_le F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t, t', ind, rfl, rfl⟩ := exists_jointly_independent_spanning_sets S S'
  obtain ⟨u, hu, valuation_int_eq_one_of_not_dvd_1, exists_injective_matrix_extension⟩ := formally_etale_derivation_extension ind (S := map_aeval_eq_zero_of_ker_le F (Finset.range d))
    (Set.union_subset (subset_span.trans h) (subset_span.trans h'))
  have : Finite ((fun l => single l (1 : F)) '' (Finset.range d : Set ℕ)) := Set.toFinite _
  have fin : Finite u := LinearIndependent.finite_of_le_span_finite _ valuation_int_eq_one_of_not_dvd_1 _ (by
    rw [← linearized_chart_eq_span, ← exists_injective_matrix_extension]
    rintro _ ⟨x, rfl⟩
    exact subset_span x.2)
  have card : (Finset.range d : Set ℕ).encard = u.encard := by
    lift u to Finset (ℕ →₀ F) using Set.toFinite u
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, ← finrank_span_finset_eq_card valuation_int_eq_one_of_not_dvd_1, exists_injective_matrix_extension,
      finrank_scalar_extension]
  obtain ⟨b, hb⟩ := (Finset.finite_toSet _).exists_bijOn_of_encard_eq card
  obtain ⟨g, hg, val⟩ := exists_finitary_basis_change (b := b)
    (LinearIndepOn.comp_of_image (v := id) (hb.image_eq ▸ valuation_int_eq_one_of_not_dvd_1) hb.injOn) (hb.image_eq ▸ exists_injective_matrix_extension)
  have key : ∀ v ⊆ u, span F v = (map_aeval_eq_zero_of_ker_le F ((Finset.range d).filter (b · ∈ v))).map g.1.toLinearMap := fun v wed_100 => by
    rw [linearized_chart_eq_span, map_span, Set.image_image]
    refine congrArg _ (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
    · obtain ⟨l, hl, rfl⟩ := hb.surjOn (wed_100 hx)
      exact ⟨l, by simpa using ⟨by simpa using hl, hx⟩, val l (by simpa using hl)⟩
    · rintro ⟨l, hl, rfl⟩
      have hl : l < d ∧ b l ∈ v := by simpa using hl
      exact Set.mem_of_eq_of_mem (val l hl.1) hl.2
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _, key t (Set.subset_union_left.trans hu),
    key t' (Set.subset_union_right.trans hu)⟩
end Field

end Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
