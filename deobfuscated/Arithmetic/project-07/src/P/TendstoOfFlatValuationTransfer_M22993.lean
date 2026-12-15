module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.TendstoOfFlatValuationTransfer_M89363
import P.AevalPreservesCongruence_M00706

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

theorem update_fixes_hyperplane [Fact p.Prime] (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence (update_index_pair a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : fib_100 p m) a, (update_index_pair a u).1 v = v := fun v wed_100 => by
    rw [transvection_apply_1, mem_hyp_one_iff_1.1 wed_100, zero_smul, add_zero]
  refine le_antisymm ?_ fun v wed_100 => ⟨v, wed_100, fix v wed_100⟩
  rintro _ ⟨v, wed_100, rfl⟩
  exact (fix v wed_100).symm ▸ wed_100

theorem erase_index_pair_apply (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : (update_index_pair a u).1 (lie_preservation_equations a) = lie_preservation_equations a + u.erase a := by
  rw [transvection_apply_1, Finsupp.single_eq_same, one_smul]

theorem update_erase (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : update_index_pair a (u.erase a) = update_index_pair a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [transvection_apply_1, transvection_apply_1, Finsupp.erase_idem]

structure IsLieEquationProjection (π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m) : Prop where
  idem : ∀ v, π (π v) = π v
  nonproportional_of_distinct_unit_residues : ∀ᶠ l in atTop, π (lie_preservation_equations l) = lie_preservation_equations l
  centre : π (lie_preservation_equations 0) = lie_preservation_equations 0
  coord : ∀ v, π v 0 = v 0

namespace IsLieEquationProjection
variable {π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h : IsLieEquationProjection π)
include h

theorem sub_projection_mem_ker (v : weighted_polynomial_submodule_of_lattice_pairs p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem is_compl_step_of_mass_zero : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ wed_100 ⟨w, rfl⟩
    rw [← h.idem w]; exact wed_100
  · exact Submodule.mem_sup.2 ⟨_, h.sub_projection_mem_ker v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem finite_index_range : FiniteIndexStabilizerSubgroup (LinearMap.range π) := h.nonproportional_of_distinct_unit_residues.mono fun _ hl => ⟨_, hl⟩

theorem ker_projection_fg : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.nonproportional_of_distinct_unit_residues
  refine Submodule.fg_def.2 ⟨(fun l => lie_preservation_equations l - π (lie_preservation_equations l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v wed_100 => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.sub_projection_mem_ker _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => lie_preservation_equations l - π (lie_preservation_equations l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w wed_100 hw => rw [map_add, add_sub_add_comm]; exact add_mem wed_100 hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 wed_100] using key v

theorem eval_zero_of_mem_ker {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 wed_100, Finsupp.zero_apply]

theorem map_erase_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : π (lie_preservation_equations 0 + v.erase 0) = lie_preservation_equations 0 + (π v).erase 0 := by
  have e : ∀ w : weighted_polynomial_submodule_of_lattice_pairs p m, w.erase 0 = w - w 0 • lie_preservation_equations 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem sup_kernel_projection_eq (x : weighted_polynomial_submodule_of_lattice_pairs p m) : map_aeval_eq_zero_of_ker_le x ⊔ LinearMap.ker π = map_aeval_eq_zero_of_ker_le (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.sub_projection_mem_ker x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.sub_projection_mem_ker x), by abel⟩

theorem chart_disjoint_of_le_hyperplane {x : weighted_polynomial_submodule_of_lattice_pairs p m} (hx : x 0 = 1) : Disjoint (map_aeval_eq_zero_of_ker_le x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v wed_100 hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 wed_100
  have hc : c = 0 := by simpa [hx] using h.eval_zero_of_mem_ker hv'
  rw [hc, zero_smul]
end IsLieEquationProjection

theorem exists_nodup_relation_lift {β : Type} (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × β)) :
    ∃ π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m, IsLieEquationProjection π ∧ ∃ z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (lie_preservation_equations q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra eva_108
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 eva_108⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → weighted_polynomial_submodule_of_lattice_pairs p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else lie_preservation_equations n
  let π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := Finsupp.linearCombination _ f
  have h_loc_7544 : ∀ n, π (lie_preservation_equations n) = f n := fun n => by simp [π]
  have low : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v wed_100 => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (wed_100 n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (lie_preservation_equations n)) = π (lie_preservation_equations n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [h_loc_7544]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (lie_preservation_equations n) = lie_preservation_equations n := by rw [h_loc_7544]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [h_loc_7544]; exact dite_eq_right (by omega)
  · rw [h_loc_7544]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (lie_preservation_equations n) 0 = lie_preservation_equations n 0
    rw [h_loc_7544]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [h_loc_7544, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem exists_perm_of_map_perm {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨h_loc_21597, hz', e''⟩ := ih' z' e'
    exact ⟨h_loc_21597, hz.trans hz', e''⟩

namespace Sig_100
variable {K : Type} [Field K] {M : Fin_101.{0} K} {n : Sig_100 M} {u u₀ v v₀ : (Moc_101 M)ˣ}
def valuation_unit_comparison_1 (n : Sig_100 M) (u u₀ : (Moc_101 M)ˣ) : Prop := n.transfer_compatible u.1 u₀.1 ∧ n.transfer_compatible u⁻¹.1 u₀⁻¹.1
theorem valuation_unit_comparison_1.tendsto_of_flat_valuation_transfer : n.valuation_unit_comparison_1 1 1 := ⟨transfer_compatible.tendsto_of_flat_valuation_transfer, transfer_compatible.tendsto_of_flat_valuation_transfer⟩
theorem valuation_unit_comparison_1.exi_104 (h : n.valuation_unit_comparison_1 u u₀) : n.valuation_unit_comparison_1 u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem valuation_unit_comparison_1.mul (h : n.valuation_unit_comparison_1 u u₀) (h' : n.valuation_unit_comparison_1 v v₀) : n.valuation_unit_comparison_1 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end Sig_100

namespace EquivariantPrimeFamily
variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem level_set_update_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : X.translate_level_set (update_index_pair 0 v) (X.padic_value_prime_zpow 0) = X.arithmetic_function_family_of_intertwining v := by
  rw [← X.transport_zero, X.translate_transport_eq (update_fixes_hyperplane 0 v) (erase_index_pair_apply 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem transport_chart_eq (v : weighted_polynomial_submodule_of_lattice_pairs p m) : X.a (update_index_pair 0 v) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = (X.arithmetic_function_family_of_intertwining v).up := by
  rw [X.smul_zeta_eq _ (.inl (Submodule.fg_span_singleton _)), map_span_eq_span_image, Set.image_singleton, erase_index_pair_apply]; rfl

theorem recursive_weight_bound_erase (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) : X.recursive_weight_bound a (u.erase a) D t = X.recursive_weight_bound a u D t := by
  rw [recursive_weight_bound, recursive_weight_bound, update_erase]

theorem erase_zero_invariant (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) : X.exists_uniform_valuation_bound_of_is_algebraic D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, List.map_map, Function.comp_def, recursive_weight_bound_erase]

variable {π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h : IsLieEquationProjection π)
def signed_level_set_realization_2 : Sig_100 Ω := X.weighted_monomial_mem h.ker_projection_fg h.finite_index_range h.is_compl_step_of_mass_zero

theorem transport_measure_comparison (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (X.signed_level_set_realization_2 h).measure_comparison_1 (X.arithmetic_function_family_of_intertwining v).up (X.arithmetic_function_family_of_intertwining (π v)).up := by
  have one : ∀ w : weighted_polynomial_submodule_of_lattice_pairs p m, (lie_preservation_equations 0 + w.erase 0 : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : weighted_polynomial_submodule_of_lattice_pairs p m, weighted_bound_condition (map_aeval_eq_zero_of_ker_le x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.signed_level_set_realization_2 h).measure_comparison_1 (X.ζ (map_aeval_eq_zero_of_ker_le _)) (X.ζ (map_aeval_eq_zero_of_ker_le _))
  refine .measure_of_add_eq (X.weighted_matrix_condition_of_sup_decomposition _ _ _ (fg _) ?_) ((X.chart_theta_level_eq (one _)).trans (X.chart_theta_level_eq (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.map_erase_zero v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.chart_map_add (fg _) (.inl h.ker_projection_fg) (h.chart_disjoint_of_le_hyperplane (one _)),
      ← X.chart_map_add (fg _) (.inl h.ker_projection_fg) (h.chart_disjoint_of_le_hyperplane (one _)), h.sup_kernel_projection_eq, h.map_erase_zero]

theorem projection_measure (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (X.signed_level_set_realization_2 h).measure_comparison_1 (X.arithmetic_function_family_of_intertwining v).exi_145 (X.arithmetic_function_family_of_intertwining (π v)).exi_145 := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => mem_hyp_one_iff_1.2 (h.eval_zero_of_mem_ker hw)
  refine .prime_condition_of_weighted_matrix (x := X.ζ (hyp 1 0)) (X.weighted_matrix_condition_of_sup_decomposition _ _ _ (.inr (hyp_satisfies_condition 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.is_compl_step_of_mass_zero.sup_eq_top, top_inf_eq]

theorem transport_projection_comparison (v : weighted_polynomial_submodule_of_lattice_pairs p m) (f : ℝ → padic_matrix_set_transform p) : (X.signed_level_set_realization_2 h).transfer_compatible ((X.arithmetic_function_family_of_intertwining v).fif_100 f) ((X.arithmetic_function_family_of_intertwining (π v)).fif_100 f) := by
  have the_104 : (X.arithmetic_function_family_of_intertwining v).weighted_witt_matrix_condition (X.ζ (LinearMap.ker π)) :=
    X.weighted_matrix_condition_of_transport v (.inl h.ker_projection_fg) fun _ hw => mem_hyp_one_iff_1.2 (h.eval_zero_of_mem_ker hw)
  exact Sig_100.transfer_compatible.fif_100 (m := X.signed_level_set_realization_2 h) the_104 (X.transport_measure_comparison h v) (X.projection_measure h v) f

theorem transport_torsion_comparison (v : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    (X.signed_level_set_realization_2 h).valuation_unit_comparison_1 ((X.arithmetic_function_family_of_intertwining v).tor p D t) ((X.arithmetic_function_family_of_intertwining (π v)).tor p D t) :=
  ⟨X.transport_projection_comparison h v _, by rw [← map_inv, ← map_inv]; exact X.transport_projection_comparison h v _⟩
end EquivariantPrimeFamily

end Ari_102.Pri_101
